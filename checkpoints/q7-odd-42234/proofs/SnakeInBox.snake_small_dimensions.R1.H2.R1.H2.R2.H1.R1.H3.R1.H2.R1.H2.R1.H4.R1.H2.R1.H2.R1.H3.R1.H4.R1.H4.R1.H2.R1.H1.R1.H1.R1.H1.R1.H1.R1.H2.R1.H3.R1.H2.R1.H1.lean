import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2466517 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304224751857) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 15435874321) (lf 125906229436579) (lf 125906229436579)) (lf 105015844192414) (lf 8265136760400524181660)) (node (node (lf 1302673) (lf 3457321) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 138550948364346) (lf 7315234859) (lf 7315234859)) (lf 8486466157489704943750) (lf 128108474179749)) (node (node (lf 118208171532435) (lf 3342687) (lf 118208171532435) (lf 118208171532435)) (lf 1482805) (lf 14966989007) (lf 16040960171)) (node (node (lf 1302559) (lf 13422862408) (lf 1302559) (lf 1302559)) (lf 1116994424628740264) (lf 123709622493385) (lf 132507192107185))) (node (node (node (lf 873787397950718084) (lf 3326211) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 126454038577176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 123710025162959)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 14631485530) (lf 15906349229) (lf 15906349229)) (lf 8560226109437932765320) (lf 1071984270166769830)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103366442524820) (lf 101553310987325458780586000) (lf 13429734148748914294828)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 12765570287955625001034) (lf 9445818464106941382832))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 138549740404776) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042054213) (lf 123710025179345)) (node (node (lf 29138736029715) (lf 3440961) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 66527500738601)) (node (node (lf 120407060603027) (lf 3539315) (lf 120407060603027) (lf 120407060603027)) (lf 1515577) (lf 12470404363979179180050) (lf 139104396091565)) (node (node (lf 1008894837821505680) (lf 14630469639) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107757) (lf 68725987057755) (lf 991288))) (node (node (node (lf 630829) (lf 3424537) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 14362787894) (lf 1400875) (lf 1400875)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 117108525703317) (lf 3342667) (lf 117108525703317) (lf 117108525703317)) (lf 132503030849709) (lf 14832738501) (lf 136905372803301)) (node (node (lf 6241394717) (lf 3473791) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 118761551593620) (lf 132507192058063)) (node (node (lf 93469629776035) (lf 11274616849) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 123709890977997) (lf 208915598770236)))) (node (node (node (node (lf 548883) (lf 141304157634800) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 16643981329) (lf 125906229502117) (lf 125906229502117)) (lf 4228358193) (lf 9298167940976408625308)) (node (node (lf 1433735) (lf 3244331) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 126457259802696) (lf 4094009381) (lf 4094009381)) (lf 12101532530700077023300) (lf 127558718357668)) (node (node (lf 7896026205551422750854) (lf 3490145) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 29140480991253) (lf 16040714443) (lf 15973843114)) (node (node (lf 6375612447) (lf 1753221) (lf 6375612447) (lf 6375612447)) (lf 94902964506261946789871642) (lf 119311307448473) (lf 141303419363537))) (node (node (node (lf 303109) (lf 3482023) (lf 303109) (lf 303109)) (node (lf 100617059377319) (lf 98967321215016) (lf 100617059377319) (lf 100617059377319)) (lf 97322144410151951708749891) (lf 1008928926708908190)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 16107880560) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 57731273498697)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680295) (lf 123709085556937) (lf 16980517101)) (node (node (lf 8191210140627843104918) (lf 11274616839) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124085) (lf 122610379350219) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335497) (lf 116560312827956) (lf 101716168335497) (lf 101716168335497)) (lf 117111478853827) (lf 141302345490593)) (node (node (lf 46731190542357) (lf 3359043) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 136354743648356) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 120409073901723) (lf 3219847) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136309) (lf 51132995510293) (lf 1957999)) (node (node (lf 2617548835) (lf 15301640199) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 51133398294557) (lf 17249018073))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 11745468587) (lf 126456051843126) (lf 11745468587) (lf 11745468587)) (lf 56630151028807) (lf 59930162520133)) (node (node (lf 7822122132367603810436) (lf 3277139) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1080961229026328720) (lf 1695823) (lf 136904835899561)) (node (node (lf 85837127663781805736280084) (lf 1089553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 14967054551) (lf 1080995317645164718)) (node (node (lf 55528894275619) (lf 12214255633) (lf 55528894275619) (lf 55528894275619)) (lf 4228309039) (lf 139103053766869) (lf 141304224522429)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855876) (lf 92369177608216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4094107681) (lf 6510338127)) (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 14363033684) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 57731273482279)) (node (node (lf 10330428900450345582600) (lf 3424613) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 6375596055) (lf 15301640197) (lf 6375596055) (lf 6375596055)) (lf 11584825526706189451290) (lf 136904298930329) (lf 141303419347153))) (node (node (node (lf 1351813) (lf 3178761) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 116559507521576) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 111063963566275) (lf 53332690051153)) (node (node (lf 5570224147) (lf 3359035) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 125358956118106) (lf 4228243499) (lf 4228243499)) (lf 13893214411) (lf 62129454243881)) (node (node (lf 50031738740763) (lf 3457393) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835849238) (lf 8265082710607389065360) (lf 15906676941)) (node (node (lf 2214830105) (lf 12214919222) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 122060556427466) (lf 2039991))) (node (node (node (lf 7379382255801213173892) (lf 3227925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 125908377182403) (lf 9445746397716005191888)) (node (node (lf 83418980732527781374738436) (lf 3211591) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 128108608659657)) (node (node (lf 981886983952629915) (lf 3441021) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772715033) (lf 12544200348022960848916) (lf 7584211023)) (node (node (lf 3422871587) (lf 16107044871) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 68725987057749) (lf 16711884985))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 30238650343447) (lf 3473749) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 5302214727) (lf 132506789159081)) (node (node (lf 14832345243) (lf 11274616837) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 119311441764553) (lf 13577312605488510992464)) (node (node (lf 55528894341157) (lf 13422960712) (lf 55528894341157) (lf 55528894341157)) (lf 4228341815) (lf 123709890928845) (lf 139104060407996)))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 116558433779736) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969645944864) (lf 12913153249393756454942)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 12685025453) (lf 126458065109076) (lf 12685025453) (lf 12685025453)) (lf 128107668971721) (lf 13208364209916567371814)) (node (node (lf 101715094446217) (lf 3408231) (lf 101715094446217) (lf 101715094446217)) (lf 103916265447573) (lf 53331750395977) (lf 68727060930637)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 1794139) (lf 9445818464107210014928))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 125355600674856) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3522875) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 138553095848026) (lf 7449600047) (lf 7449600047)) (lf 13893198019) (lf 66528037642341)) (node (node (lf 87421711769747) (lf 3391859) (lf 87421711769747) (lf 87421711769747)) (lf 12416639143) (lf 5704933443) (lf 139104396091621)) (node (node (lf 87046200935750735069642768) (lf 14227767303) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860061) (lf 122060489179290) (lf 136354878636214))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377247941) (lf 9445746397715736690848)) (node (node (lf 99516339626131) (lf 3457353) (lf 99516339626131) (lf 99516339626131)) (lf 7583703085) (lf 15906480331) (lf 132506789404841)) (node (node (lf 1946378261) (lf 3359103) (lf 1946378261) (lf 1946378261)) (lf 3825639449) (lf 121510330671253) (lf 13503521126143398363182)) (node (node (lf 87650737709102135901454371) (lf 16912449543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429913260) (lf 68725718556749) (lf 1153058409375531192))) (node (node (node (lf 647185) (lf 3309863) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 13134568224772871192612)) (node (node (lf 118207768879251) (lf 3391835) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 12684861589) (lf 12214255621) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 136904298930391) (lf 13577312604388730732592)) (node (node (lf 99517145063587) (lf 14630469649) (lf 99517145063587) (lf 99517145063587)) (lf 4228309023) (lf 139103322218653) (lf 25636356158))))) (node (node (node (node (node (lf 155655) (lf 141304224751841) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 15436226662) (lf 99517413531813) (lf 99517413531813)) (lf 105015844126878) (lf 9298167940976811344028)) (node (node (lf 1433745) (lf 3522857) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 14362935368) (lf 3288703013) (lf 3288703013)) (lf 1646665) (lf 130307497435301)) (node (node (lf 118209782145171) (lf 3375457) (lf 118209782145171) (lf 118209782145171)) (lf 31339638579237) (lf 16040730831) (lf 15906463915)) (node (node (lf 2214846491) (lf 14227767301) (lf 2214846491) (lf 2214846491)) (lf 1116994424628740248) (lf 136904298930389) (lf 141303419363561))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 131951596797976) (lf 96218610196643) (lf 96218610196643)) (lf 5033746499) (lf 123710025162911)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 15034138720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101167217803412) (lf 101553901283135817486237712) (lf 13429788193594314162220)) (node (node (lf 12819095703) (lf 139271) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 12765570287955625000986) (lf 9445818463007429755056))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 100067638165556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042086981) (lf 141302345490649)) (node (node (lf 46730922074131) (lf 3473729) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 5436448843) (lf 57731139051561)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (lf 3825655861) (lf 1744981) (lf 139104127590605)) (node (node (lf 1008894837821472912) (lf 14630838362) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8389107741) (lf 53332555816989) (lf 8121024568))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342097980676988962) (lf 119858981978166) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8412670172896167501956) (lf 6913024067)) (node (node (lf 117110136316053) (lf 3178833) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 15906480325) (lf 132506789388489)) (node (node (lf 4093878293) (lf 3506559) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 120960574849172) (lf 132507192058031)) (node (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 4228341815) (lf 139103322218715) (lf 208915598639164)))) (node (node (node (node (lf 548899) (lf 141304157634784) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 16644186232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228325409) (lf 1826911)) (node (node (lf 1695879) (lf 3260715) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 131954818023496) (lf 7315234853) (lf 7315234853)) (lf 12101532526851584983048) (lf 129757741613220)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 14966972615) (lf 130857723052202)) (node (node (lf 2080595991) (lf 14630821978) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051498) (lf 136903762026649) (lf 141303419363505))) (node (node (node (lf 565253) (lf 3514795) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 100066832859176) (lf 127005338443943) (lf 127005338443943)) (lf 13356277955) (lf 1008928926440472734)) (node (node (lf 3422724115) (lf 3473719) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 16644751480) (lf 4228259887) (lf 4228259887)) (lf 1486230763086635074) (lf 57731273498665)) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (lf 11437260579666835947558) (lf 132505178579145) (lf 16175177933)) (node (node (lf 1318945) (lf 11275395112) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 122610379350171) (lf 203416228479026))) (node (node (node (lf 79791760605864921497911300) (lf 3326223) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222821) (lf 14362771508) (lf 101716705222821) (lf 101716705222821)) (lf 125907571876035) (lf 123709890961617)) (node (node (lf 46732801155093) (lf 3391811) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 66527500509225)) (node (node (lf 120409073868947) (lf 3375485) (lf 120409073868947) (lf 120409073868947)) (lf 3825655849) (lf 1531274456545771588) (lf 7584211047)) (node (node (lf 2885984291) (lf 15301927012) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 68725718605901) (lf 17249018041))) (node (node (node (lf 1286277) (lf 3522845) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 131953610063926) (lf 102815948431523) (lf 102815948431523)) (lf 12027628456416746422278) (lf 59930162520101)) (node (node (lf 7822230220957683957892) (lf 3375445) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1080961229026295952) (lf 5436465227) (lf 128108474212521)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 14967038103) (lf 1974385)) (node (node (lf 29140078370853) (lf 12215001142) (lf 29140078370853) (lf 29140078370853)) (lf 516151) (lf 121510733455517) (lf 140754468831452)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 4094042145) (lf 6510338079)) (node (node (lf 927837191354318982) (lf 3244337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 61029942616103)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (lf 11363464594523139899412) (lf 1712209) (lf 68727060930661)) (node (node (lf 6375858207) (lf 15301910628) (lf 6375858207) (lf 6375858207)) (lf 11584834533905444192282) (lf 136903761928345) (lf 141303419314385))) (node (node (node (lf 1613957) (lf 3211529) (lf 1613957) (lf 1613957)) (node (lf 8486322021408760414342) (lf 14362673192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1613893) (lf 53332689952801)) (node (node (lf 3422773267) (lf 3391803) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 126458467762266) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579116744491030) (lf 8855378520966094717072) (lf 15906676909)) (node (node (lf 53328528777241) (lf 12482723847) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 122060556427418) (lf 1892567))) (node (node (node (lf 7379454313395251101828) (lf 3277077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 126455917625396) (lf 128105521225897) (lf 128105521225897)) (lf 117111747322053) (lf 8302034753247350751392)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719401) (lf 136355548954736) (lf 3288719401) (lf 3288719401)) (lf 14027432139) (lf 128108608659625)) (node (node (lf 981886983818403986) (lf 3473789) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136297) (lf 1531274456545656852) (lf 7584210991)) (node (node (lf 6644097059) (lf 16107233392) (lf 6644097059) (lf 6644097059)) (lf 139100905971885) (lf 53332555767837) (lf 141303956185305))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11745452195) (lf 116560715481146) (lf 11745452195) (lf 11745452195)) (lf 118211393167559) (lf 13134568226422340206660)) (node (node (lf 10256524826167014998022) (lf 3490133) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3557187603) (lf 6375989323) (lf 136904835670185)) (node (node (lf 10805813397) (lf 11275378728) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 136903762043093) (lf 13577312605488510992432)) (node (node (lf 88253503491431971867082756) (lf 14227767313) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341807) (lf 139103322218709) (lf 7449862207)))) (node (node (node (node (lf 1335443) (lf 3260675) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 14362542104) (lf 56628003266595) (lf 56628003266595)) (lf 1441185969377509408) (lf 123710025195735)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (lf 119311039013001) (lf 13208337187768711561254)) (node (node (lf 119309428007061) (lf 3424615) (lf 119309428007061) (lf 119309428007061)) (lf 101716973625493) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 14966595743) (lf 16107217008) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 52233044189211) (lf 9445818464107210014896))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 126455112319016) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 1585320401457250336)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (lf 14698537163) (lf 62129454227529)) (node (node (lf 102815008792731) (lf 3424627) (lf 102815008792731) (lf 102815008792731)) (lf 12819292327) (lf 5704933395) (lf 132507057823949)) (node (node (lf 123705863954585) (lf 14228185172) (lf 123705863954585) (lf 123705863954585)) (lf 4094074925) (lf 1810525) (lf 2039929))) (node (node (node (lf 368645) (lf 3227927) (lf 368645) (lf 368645)) (node (lf 8560118005452542083208) (lf 102266795671606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7822338331541218279556) (lf 9445746396616225063072)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (lf 7583703081) (lf 14027432133) (lf 136904835915977)) (node (node (lf 4093878299) (lf 3383707) (lf 4093878299) (lf 4093878299)) (lf 8120639541) (lf 120960776315076) (lf 16175194343)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 1135011022429913244) (lf 68725718556701) (lf 2072701))) (node (node (node (lf 385055) (lf 3375401) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 126456320278586) (lf 1417261) (lf 1417261)) (lf 7896134315035445444742) (lf 13134568226422339960868)) (node (node (lf 118208171548823) (lf 3490139) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 7449862223) (lf 9150666052579047833768)) (node (node (lf 14832345237) (lf 12214902838) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 123709622509721) (lf 132507192107241)) (node (node (lf 125905424130211) (lf 15033171985) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309487) (lf 139103053717709) (lf 210014103650366))))) (node (node (node (node (node (lf 286727) (lf 141304224686305) (lf 286727) (lf 286727)) (node (lf 125905692598437) (lf 16107044881) (lf 125905692598437) (lf 125905692598437)) (lf 105015575691422) (lf 9298167940976811278492)) (node (node (lf 1695889) (lf 3162411) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 123158724870216) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 129757943210180)) (node (node (lf 6715326495144419672198) (lf 3408225) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661834789) (lf 13893198023) (lf 16040681643)) (node (node (lf 2214846487) (lf 14228168788) (lf 2214846487) (lf 2214846487)) (lf 1116994424628641944) (lf 123709622493337) (lf 132507192074449))) (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (node (lf 100616656707747) (lf 136349643374616) (lf 100616656707747) (lf 100616656707747)) (lf 5570617411) (lf 122610245099727)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 15302574180) (lf 1433647) (lf 1433647)) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366241058964) (lf 132505178595529) (lf 13429788191944442740780)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 12765570287955624935450) (lf 811091))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 102266661453876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 97926090784102505085681668) (lf 141302345490641)) (node (node (lf 46732801122323) (lf 3522881) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 66528037642313)) (node (node (lf 102815008776339) (lf 3449251) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813353) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 1008894837687255184) (lf 15033171975) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 68723570810925) (lf 51133398294605) (lf 8121024568))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 1342104577880981547) (lf 123157516910646) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1630279) (lf 6913024035)) (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (lf 132503030833321) (lf 15906611405) (lf 132506789388457)) (node (node (lf 6241361941) (lf 3539327) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 990910679573102740) (lf 16040911055)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 4228341791) (lf 123709890977949) (lf 141304224653533)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304157569248) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 16912449553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228259873) (lf 6510338139)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 12101532530700077006856) (lf 1062977070777794724)) (node (node (lf 18143619768341) (lf 3375461) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782372) (lf 16040714439) (lf 15839346858)) (node (node (lf 4228112411) (lf 15033171973) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051482) (lf 136904298930377) (lf 141303419347177))) (node (node (node (lf 1122437) (lf 3547567) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 1004422578034032798)) (node (node (lf 5570207763) (lf 3506487) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 16913186940) (lf 7449485359) (lf 7449485359)) (lf 1486237360290627659) (lf 66528037642343)) (node (node (lf 50029859676187) (lf 3408241) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579666835947542) (lf 132506252353741) (lf 16175177901)) (node (node (lf 2214846489) (lf 12080701492) (lf 2214846489) (lf 2214846489)) (lf 4094124061) (lf 121510733373595) (lf 2040039))) (node (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 119858847760436) (lf 97318121808009) (lf 97318121808009)) (lf 117111747289283) (lf 123709890896033)) (node (node (lf 46732801187861) (lf 3195205) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 131956831289446) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 132506789404901)) (node (node (lf 837756402579759250) (lf 3391869) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655833) (lf 1531274456545771540) (lf 62129856897103)) (node (node (lf 6644080675) (lf 15435874311) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 68725718605853) (lf 16712016089))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 11611234467) (lf 136351656640566) (lf 11611234467) (lf 11611234467)) (lf 113812943986883) (lf 59930430971973)) (node (node (lf 7822230220957885309060) (lf 3391829) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691421747) (lf 6376005711) (lf 136905372803273)) (node (node (lf 10537361557) (lf 10200743941) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 999917878962077846) (lf 62129856913489)) (node (node (lf 55528357437477) (lf 12482723857) (lf 55528357437477) (lf 55528357437477)) (lf 516143) (lf 139103053766861) (lf 140754468831420)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 100065759117336) (lf 56627600613411) (lf 56627600613411)) (lf 1441185969646010416) (lf 6376087631)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 123159530176596) (lf 15906218155) (lf 15906218155)) (lf 128107668906181) (lf 61029808365607)) (node (node (lf 101715094462601) (lf 3539301) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608667668) (lf 53331750412361) (lf 62129722662989)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 9150593986187843141784) (lf 141303419314353))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 119858042454056) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 42336097181763) (lf 1585320401457348688)) (node (node (lf 5570256915) (lf 3440955) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 131956025983066) (lf 4228243495) (lf 4228243495)) (lf 13758980291) (lf 66527500754985)) (node (node (lf 10404224882845128286226) (lf 3539313) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091735) (lf 8855446076609906966672) (lf 16980484301)) (node (node (lf 6509830173) (lf 12483354682) (lf 6509830173) (lf 6509830173)) (lf 68723570860085) (lf 999920078253801626) (lf 1892535))) (node (node (node (lf 237585) (lf 3293461) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 131953475846196) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 9445746397716005191840)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703087) (lf 138554572243056) (lf 7583703087) (lf 7583703087)) (lf 13758980293) (lf 136905372803303)) (node (node (lf 1286173) (lf 3506557) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 121510599237829) (lf 7449927759)) (node (node (lf 3422904355) (lf 16643981319) (lf 3422904355) (lf 3422904355)) (lf 139100905971869) (lf 68725987057741) (lf 141303956185273))) (node (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (node (lf 12550791339) (lf 14362820666) (lf 12550791339) (lf 12550791339)) (lf 127007486189767) (lf 13134568226422340206628)) (node (node (lf 87421443301523) (lf 3539285) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 7449731147) (lf 9150666052579048063176)) (node (node (lf 12684894365) (lf 12080021509) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 119311441764505) (lf 13577312605488510795824)) (node (node (lf 88255274378863047984037892) (lf 1753105) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341791) (lf 123709890928797) (lf 25636487262)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 119856968712216) (lf 56628540137507) (lf 56628540137507)) (lf 1441184869865881632) (lf 123710025195727)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 136353669906516) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 16040927463)) (node (node (lf 101715631349897) (lf 3457383) (lf 101715631349897) (lf 101715631349897)) (lf 103915996881045) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 51133398278171) (lf 8892402629997261095088))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 57727649128485) (lf 131952670539816) (lf 57727649128485) (lf 57727649128485)) (lf 46734412161093) (lf 1585320401323032608)) (node (node (lf 84672462880915) (lf 3375425) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 14698504387) (lf 62129454227497)) (node (node (lf 120407194837147) (lf 3473779) (lf 120407194837147) (lf 120407194837147)) (lf 12819292311) (lf 6107586627) (lf 132507057823917)) (node (node (lf 123705863938201) (lf 1753095) (lf 123705863938201) (lf 123705863938201)) (lf 4094074909) (lf 53332555817045) (lf 991336))) (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 109963377180726) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412634141899923931268) (lf 6913040483)) (node (node (lf 117110136283283) (lf 3244363) (lf 117110136283283) (lf 117110136283283)) (lf 91882494582086001678942224) (lf 14832771277) (lf 136904835915945)) (node (node (lf 6241361947) (lf 3408255) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 990910679573102740) (lf 16175194319)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 1135011022429847708) (lf 105180088500219139439820828) (lf 68726792364093))) (node (node (node (lf 647215) (lf 3408169) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 8486430125394151096454) (lf 130307766132933)) (node (node (lf 118209782161559) (lf 3277149) (lf 118209782161559) (lf 118209782161559)) (lf 3959840787) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 14832607389) (lf 12482723845) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 136903762043081) (lf 141303419363565)) (node (node (lf 99517413499043) (lf 15301640209) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 139103053717661) (lf 210014103650366))))) (node (node (node (node (node (lf 286739) (lf 141303956250849) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 16107315312) (lf 125906229469349) (lf 125906229469349)) (lf 860289795624386718) (lf 9298154428528259072156)) (node (node (lf 1302663) (lf 3195179) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 57729796874309) (lf 129757943210148)) (node (node (lf 7896026205551489900678) (lf 3440993) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 33538661834773) (lf 14966972619) (lf 15973843146)) (node (node (lf 4228128799) (lf 1753093) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 136903762026697) (lf 132507192074417))) (node (node (node (lf 172037) (lf 3449251) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 138548666662936) (lf 127004935774371) (lf 127004935774371)) (lf 6644392003) (lf 122610245099679)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 15436791910) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163456660) (lf 132506252353743) (lf 16175177957)) (node (node (lf 14966841503) (lf 10201653272) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 12765561280206010400794) (lf 811059))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919941079177) (lf 109963242962996) (lf 92919941079177) (lf 92919941079177)) (lf 97926681079912863791333380) (lf 123710025113761)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 131956697071716) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 66528037642281)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813337) (lf 46734814781461) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 15033491552) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 68725718605909) (lf 17249018089))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 125356540198966) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 1876069)) (node (node (lf 6641530511650192507012) (lf 3342673) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 797232803100295312) (lf 8707854109071898132676) (lf 136904835899593)) (node (node (lf 6241624093) (lf 1089543) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 122610110881991) (lf 16040911023)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 516155) (lf 121510733455565) (lf 141304224653501)))) (node (node (node (node (lf 1204357) (lf 141303889133792) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 16912621692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4094107697) (lf 53332690034719)) (node (node (lf 1695903) (lf 3178801) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 114912455614661) (lf 1892455)) (node (node (lf 10330428900450345598996) (lf 3391845) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608782356) (lf 16040845519) (lf 15973564586)) (node (node (lf 6375596059) (lf 15033475168) (lf 6375596059) (lf 6375596059)) (lf 11584834534455803985946) (lf 123709622395033) (lf 132507057856721))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 109962437656616) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 1843297)) (node (node (lf 1812127763) (lf 3522871) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 123159932829786) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 62129454243913)) (node (node (lf 50031738724379) (lf 3441009) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 132506252353737) (lf 16980484325)) (node (node (lf 6509830175) (lf 12214255623) (lf 6509830175) (lf 6509830175)) (lf 8389107771) (lf 122610245001371) (lf 2040023))) (node (node (node (lf 6198790635083801870468) (lf 3195157) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 123157382692916) (lf 128104984289445) (lf 128104984289445)) (lf 125907840311491) (lf 141302345375905)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8781505959783715651750) (lf 136354877866086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 3416479) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639543) (lf 1531270608053633044) (lf 62129856897071)) (node (node (lf 2886000675) (lf 15436144742) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 53332555767885) (lf 16712016057))) (node (node (node (lf 1679517) (lf 3424547) (lf 1679517) (lf 1679517)) (node (lf 12550774955) (lf 138550679928886) (lf 12550774955) (lf 12550774955)) (lf 118210990497987) (lf 59930430971941)) (node (node (lf 1237015) (lf 3424597) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 7449747535) (lf 136905372803241)) (node (node (lf 12684861595) (lf 10201636888) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 123709622509781) (lf 62129722499121)) (node (node (lf 55528894308389) (lf 12483436602) (lf 55528894308389) (lf 55528894308389)) (lf 516127) (lf 139103053766813) (lf 140754468700348)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 109961363914776) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969646010400) (lf 6376087583)) (node (node (lf 270353) (lf 3227955) (lf 270353) (lf 270353)) (node (lf 11879686309) (lf 125358553464916) (lf 11879686309) (lf 11879686309)) (lf 128106595131529) (lf 13208364209916567371846)) (node (node (lf 88520954912905) (lf 3359079) (lf 88520954912905) (lf 88520954912905)) (lf 103916265447589) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 9150593986187708924056) (lf 141303419117745))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 123156577386536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734143692867) (lf 1585320401457348640)) (node (node (lf 10134659219) (lf 3506491) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (lf 14698520779) (lf 57731273269289)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819308727) (lf 6107603027) (lf 16980484269)) (node (node (lf 6509830169) (lf 13422878792) (lf 6509830169) (lf 6509830169)) (lf 68723570860077) (lf 120960977551514) (lf 1761463))) (node (node (node (lf 368657) (lf 3326229) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 125908377215173) (lf 9445746397716005126304)) (node (node (lf 117108257235091) (lf 3424585) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703017) (lf 138555109113976) (lf 3288703017) (lf 3288703017)) (lf 14832738507) (lf 132506789404873)) (node (node (lf 2214830107) (lf 3539325) (lf 2214830107) (lf 2214830107)) (lf 3825639465) (lf 119311307415701) (lf 7449927727)) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (lf 851282596235411612) (lf 68725987057693) (lf 141303956054201))) (node (node (node (lf 385041) (lf 3227943) (lf 385041) (lf 385041)) (node (lf 12550758563) (lf 123157785346106) (lf 12550758563) (lf 12550758563)) (lf 127008023060679) (lf 13134550210374361710628)) (node (node (lf 100615582834835) (lf 3359067) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 14832378013) (lf 12080685108) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 123709622509769) (lf 13577312605488242360368)) (node (node (lf 95119098552483) (lf 1753233) (lf 95119098552483) (lf 95119098552483)) (lf 4228309039) (lf 139103322218701) (lf 25636487230)))) (node (node (node (node (lf 1597603) (lf 3293443) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 125354526933016) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 123710025195679)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 138552693194836) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 16040911047)) (node (node (lf 6789122479188201341064) (lf 3178861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442524836) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 52232909905947) (lf 9445818464107209818288))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 136350717116456) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530505183301) (lf 141302345490653)) (node (node (lf 1220629) (lf 3408193) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 102814874558611) (lf 3506547) (lf 102814874558611) (lf 102814874558611)) (lf 855785096552431766) (lf 6107586579) (lf 139104396091597)) (node (node (lf 725166411895472272) (lf 1753223) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107765) (lf 53332555817037) (lf 8121024568))) (node (node (node (lf 630813) (lf 3408153) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670170696942895236) (lf 6778806339)) (node (node (lf 99516339658901) (lf 3260747) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 15906513101) (lf 128108608430249)) (node (node (lf 2214830101) (lf 3441023) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 120960776315028) (lf 16175194287)) (node (node (lf 11476983971) (lf 10201735192) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 123709890978005) (lf 208915598770268))) (node (node (node (lf 9961593105864873607174) (lf 3424553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 8486466157489772093574) (lf 130307766132901)) (node (node (lf 100615985488019) (lf 3318163) (lf 100615985488019) (lf 100615985488019)) (lf 92484965266054652776169490) (lf 14027448519) (lf 16040960203)) (node (node (lf 8117414157133615939732) (lf 12483338298) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 833265998702641304) (lf 119311441666201) (lf 132507192107217)) (node (node (lf 125905692565667) (lf 15302008932) (lf 125905692565667) (lf 125905692565667)) (lf 105015844192430) (lf 9298167940976811344076) (lf 210014103650366))))))
set_option maxRecDepth 524288 in
private def p2466517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec1aa8c4d140e2d2c2b88c3513e12d2e6268a0715e22d2c4ff4c4d989a314e35187be989b028c0508c4c9697306405180a1013a252c3df87df0d461c443d18a070d8a2d2c4f846298f4e1a62041c7b7188e182c2dd8085010218fc31485ab010531463b8895992b227be4ad892a8107020c507482f8ed21c1a041c9eb010602042028bbb12b220bc4a587e3074e0ebc4f74355813e02741a0834906aa279c4ef857501c604a2627cbbf0fc531363d187a10e221d243ef8bbf0fe9312e31b87e3189325344824c4780d2021404085e90be618a2622c2ed061930262328c08988302fc6204c4381ba0c921c0c38101c60e12620c4330ac130de0f78b3c80d301a44fb8c37140e310435187bd1855310639480a301420274620875b0f46280c4008a0b0f7a1f0460086b506820d6c4ff89e313ce081c12f4c41814602843d087e50f3930de4fb8c370f6e27aa61fc7490fe930f611d8772986f30dc6154c3b8d9e1da261cc7110ce530de61a89f115ce30dc23b8a02986f028c04e87bd0f821a8c1aa84a50afe277a61ac6c50f7930ce60c89029863032c1884c2f84321a62616c51f0c6930ae3d78a0a98530864613c3eb177630961958c2392be22a64a288a89843257c60fc945123530760f7830d113e2cfa60dc9631056152a60cc82f12b22eea034c9f700d20194304861b0c0d27be1cf89ee982f2bac4f548ed86921f02412c82511d930561b387c098270e9c3f14c11836e18da607c6cb0f85303616d877298171d243ce4c098e921a5a603c5e30fdd30161f38b62918b105c416c82d11892bde57b89109807147c3b847798a3e1de2600c6a70f792ffe21f867297fb0f8c1964bfb8ba62fe629c853b161920564a4881496272c4c03f4bf785da0cb25fac0c7061d2fce1d4841697e30d6c5f7c2ef07520c3241ac83500c52fb60f78b3e9027032c2a64811902620425f5c3bf0fc52fa6065830e924f01fc3ac884911fe249a3fdc3e70ff5236e4a388da87b710b426a846087b30f6c03683d897cf1fbc3f685fd170d2f9632e875b159d2f8e3f1894b105e25645814be1966e12fa542c4e108b515f62be8a850af22a0a2bec57d0b1a2a8a5efc6b70d621aac563852f150d2f76270846097b72a943528aa697b31a8c018803313021b0c5ebc68913252f565e98a890d8628ea5e9c6a90d5628ba58ec5ef16392f462c78658979f0d6c3e04bcd8f460b043cc4825904a241431b4bcb8446096a46cc93311b12f263888684978f115c2b24bc5853a01ca5e1c5ef16092f063ef8bbf96ae252a5dec74b11e52eee1f587f897730a741914bb7968624325dac6a30daa1b844ca8b5313212ece10386e50d0d2ec639487ea975f0d843e04bad840e1b945d5c7270d0d13be27684ee96d700ac0138b6a90970d543e0482380fe208c4254ba9876a0e325d3c3cd0fe12e960a583a497471cec0394883905a220a5d0c7550fe921fe4a2887e973f2e643f14b9d92b220bc486867696a700ac0148b529737115c3424b878e7e2e1a5cccaf711392e5e3a58b958cba1a5a5c9c65d0d352e4632e874b0d4a1a625c7c7f5171b2d5c4814b8b8592024a5c4c89b117d13be27787f49137253c44d490f929e243a5c3c74100e52e16584887a9707114c2ad48a5914a256c45e4863928e218a5c0c1a708092dfe3fc84fb0fed210e03f8137108621964a4886496fb22645bdc82f12b21fe25bcc3cd073d2dde10386eb0d0d2dd622c807291030ebc3f14829905222025b9c7ab1132256c49b4b6996d226725b8c625097616e25b7c44d0ab52db63a2807296d717442a94b698f5e261a4a6c94f12992d9e5ab8898911700ac013888a96cb2c2444c4b638c1a1fe25b0c7b7130d2d7e25e85b896bb177c2d948a3905a228a479c82f12b21fda415c82b11e52d6e2a78913922624cc47848a191e6242c4504b59929e23b244fcb2d113d2d5e4ad895896ab207409b4b538cba19da5a8c813110a098a43bc94310ed2d3e1c588b1905e22c25a6c029004e0c425a5c457094d2d2639787ec91a7250c469481780fe210c40b888704c5222e29b854e903b21a440e888b04c52d1e492888a968b0bbc1da830c9687256c48b4b4189c201ca59fc4410ced2cf632e8674966f135c59b482785da25644af882f104e226445e88a9061e105c086832c96771a2434384e30e7a01ca59cc2770e1d2cde26c87ea966b22ac48ec93312392cce05f854c96630e7c0d385b2965f052c2d94b2d9052244a595c4410a952ca610c832a964f13943834b25869e1efa591c82511da1532590c0c50a992c7e34586850dd2082a585c00d03e22c2a58ec5ed00e52c6e1e88b0496331c2438782a109b201ca58bc2c903c12c561ad8af29627210c41bc063102e20da408c81100192c4625e870c961f0334586c00d1617018c408894710692c264ad88a4960f236c4a388e2960b1cdc39a807296070fc43fb4b018e262bfe1df87e095fb087410f8afb801a01fc40a894910852be6421807e95ef209c4a84af5885a1c1a579c6ad0f7d2bc635c87be95df038c2b04ae995d22bb65358aeb869e1f02574c7c1069e29a4573c6ad0f792b96103868895c72b7456f834f040e2b861b28a2a95bf0d0418f8add869e0d6c5214adb95b62b2456786a515a52b6e56d8ac50d5a2b1a56dc6a70d722b3256cc02f017205b40a6808100e5) (ReplayFast.packedGroup 6 0x1f824dbc707129e1d1a4dac68b129307744a449b18d8e1efa4d6c1ef168926ae5338375143d269e2d485eb129e01ca4d2c0dd13430c8c190829d0419262e25e84b70b5211742ad497f85de0d5c0f7830c92d70f8c1a5841492b712f4218494f8e0e0a5438749498522082a4a3c2f507c60d2c10c832b114a10524a2c1ed1679227e355889e92871a945cb4021933600824a0c989128524fe4c28940927b25ec49f493b934224f249cc98f127524de4cf8938924b260449b490b92ee249247fc96f121523ee4cb88fe91f3264c47d48f792e623e2474c97f11ed22ee4c588e8814325ac45d403d805a00f204ac0311509024e15d80a080a700b4029404f805a013a028c02d00a1012604a8048808f0254023404b812a012a024c0350091011e01a8046809700d402540198032024a00bc0170125005600a80928043274c0104943937e00824a0c9bb004124fe4d88020927b276c010493b938e008249cc9d7004124de4db8020924b26b4010490b934e008247fc9cf004123ee4e5802091f326ac01048f7936a0082474c9c3004122ee4d28020811302240104087810e0082021c043004101060208020807b00f4010408b8116008201fc03f0041018e45d8062801b22ec00648579176215a03fc8ff00fd207e47f881e90ab23fc42a483b924a20ea410c9251041206e492881a91bf249446f42ff92860bfa40cc943103121ce4a1887290b7250c42d485192862142443c949110d213e4a4884e910b251c442486b928a21aa0ecc94503b1232e4a789388853253c21448c9929e23e2459c94f116521264ad8848907f256c41f48c792b623da0b4c8c702d122e646388b8912f242c47d47ab92821eaa437c93f0f5521ae49d87aa909324dc3d54847927a1eaa2a0c8e90a8110a64658428907f232421442ff912e0bfa0ecc86f03b105a6435816880ff212403f483b908e01fa031c83f00c520e641c8062904320ec031400d9042003240fc81f0019206e40d800c903320640064827868e209a60ec6c318392ede32e8bb695fb00e457e4ca78f822b0227fc04309fd328e1be8caa986f0df46514bdd8d5630da079c03701e50b7604c82dc8373025c0dc40d1804e03420f9c02903e507d601481f4844300e4110446b807611aa223c02b088d111601584448a43026c2904049804a0122023c025008d148e04d85228097009402540cf804e033a542c291194d02860508cea8a6b00cc542453180662f72240c043090111ee021847a88ff010c23f447d808611f222fc03308bd014e01e80528147028c2984533814614d2175c0a30a65039e01780e681d300bc07440eb805e03aa173c0a105cd06fe05082ea813f027c0df41c3813e070a027c03d009d071604f81c480a300f40284105807e0412083c03f020d08d60208234821300fc084445b8066116a076c02f01d90ba605082e8842300c410841c1813e0702119c041046508de02082368463010411844618066118222ec03308b9118e0198462841f00c4107420d80620832105c031041532a60178ca887b700cc1ed4ceb851e0ba2674c1b706b2105a673c17d0c1201c41ef4ce589761c32671c9590fed338628785010f41337e3cd85030f453376242877099b71afc3de4cd989761d943834cd7809a1292288c4bb0a213356026812899a71c0c2db4cd1861a22764a2889c999f08143434ccd8e621c1c26a8684999706841cf4cc98e561cb40394cc7960a1fb2662c26f07392106420807e998713843454cc18bae32fe1e387e2856f0ae415b832a997b0fe465dc6130ff132e613782a2996f0594187483d80c623fc41e4cb58f4a19ca659c5c1152532c63cd84df0f41205640a800c995f0aac154832a995b02fc18748cd92922332655c6f30b261f62654c0b902da03aa653c1dd041d32960ef839c994701342c9812699430a441ce4c9f843a199434c4c9d84ee0e724f7c44b0d09245e4f78916993712e42184c998ee61f844a6892c992f11543424c95874a0e740b78b1897471cf45d1491b928a246c34c4c9385ea0fc41c64c918bd21fbc200c5b30b620a840b78b3700e50ffe200808d07fd323e35987bc98a331445814c8d923625144af87f6991728dc55f8a7705b60f9c20a44ff88f613fc286879c991317f42fd8072990f17dc2fc8072990b01bc03883d699070c8c18f817901d132061a58c7f85ea0f8c195493992721eaa63ec1fb0d0d2e2e0208b8a98f700bc019856098f314dc5954c7785320f5a63ac2ef05da296a639c5730abd227e0f7889f186d31c60b785b69083251c420489f913e0c325dbc697176e19ca637c02f0066158a636c2ef0619244e2a589130ced30ae2dd8880982f1a9433948ef928a23ba488c945122127de4fb8c17185521864a2886098cf319c4b04c6987d60bb45f5834318d131ae4a888d7928a235a634c95111520cb260bc9f70f6e305a457c8c7115d319e48e869698cb1d243844c638882154a630c6b90f79317e3a487f692670d943e24931926624c2244c51f091131763d6876898b712fc3864c598dc62e6a62bc3e70fed31563d3832a908b211403f4c4d8d9a1a12623c51f169706dc31e4a0f8e921e7a503cb8d0c6d2426485890893e309dc1d24355874e0e7a042c7110d0d020e35187bc80d3020c0348085010218ac2ef862c810730ac04187b713d6311c50780690c16)) (q (ReplayFast.packedGroup 6 0x36940f785991b82259441683a9082e105404b82db13fe272439c89d09b83257c44e8da512ba22cc0f581e505de16643f683a7061e0e341c580c5026e21a45a38965105a105416982629b7b1fd44b2882d1b7a36fe1fa8da89b7b16646da87f51b6f257c4ae88b312ca20b46db4dbb8e5e264a6dcc72f0fd536de44e8da505de0f9c1d4841518da0c3c1c6838b05a60b5c0f280c516a936d63d78a329b67032c6748db197120c3a6d7cb051b5b09b43844dab92ca20b46d4c3a9035e105a6d3c5d3036a18da6d2c2ef0766345e066830e992303140e58b5493ff2594416895d1166257c44e82ef07ce0ea41c6838b061e10540548137054e345a032c0fd00ca27fc6484da3803200540204da1861e05641c64c919482324456b4d9f90ca221c1318391015204da6cec88715f1354e3938d529b331ccc3454d75808a12326a9c6cd0d0d32461af8d75155927fe4ff8c91153933d638a851d0ee1324668c8a3094170bbc1f383a91aa527fe6a283571a8a17a43f58c6f1b3233b43058c91141633d439789fe9b3707bc33d4d998b323552032c0fd00ca365e3d78aac9aab2594416895d1166257c44e82ef07ce0ea46aa406580ca34c26cac2b31085354e187838d082a33a420b80a902ae0b4c0688851108934c63d78a9088031fbc20087ea9a3b02a46a94065870e0194638c5e90fd61cbc63840658bd21fbc3f582a1070e01941eb4c718bd21fbc3f582a118de3244638817900e62cdc2db80b919d531c615085e918de157c2b1858709c61174039842d18e103f668e80fd14521ebc52b87bd0f821ad468687b514a503f607e8d311a3f347c5604d9386be33d2690c5c51a41364645c89649b1f1b3c3708abd0e962afa6c3c4330a9d35960f18d378e5e1a2a07ecd371a3a03f46c38d649b1b174c2e7883687630bbc1d8454786221e942a386769b0f346407e4d659aca1ebc56b4d659aca361c6764d858e962c0a5b2cb6512fd35964ae88c9070e1ebc54e8ab70a6e16f430685a109522df45648d650e5e1fb43f5870d02fa0a4c163860104f213840ee868a9adf14e429d88108a33173c28c4b2b8a6e16f459540fd946228d429b85bd0c1a1ebc51f8c0512be258c47789090a9a152c3de87c1175e18d431b80bf090e0d046868a11035628bc2bf80fd024534de68e8d37149e1ebc5e78ac09a6f35bc68e8d85145229443d78d369b1314fc40c4d859ade34746c28bcf1b11362e3918063124536266c487af159136265be8d878c1a1ebc55b4d859ade347451c87af147e34443df86a70f6628ea6c1ca01139a2c4a6c0c1ef188135fe3658a869883243c44d867718820c426bec35f0f7d35de6bb86869af714f44654d798aea156a6bbc1e317e135be6988d1d1ade29645208ad706be35d63d98ad11ae71ad43df4d6f9a2635ba6b8c5bf0a3135be4cf8a0b17c1146628c8634847b2fc411e84149adb1a24342829f041535ae51f8d5b15a5358e16d841487630ec469cc1eb061934c63d78d1c97c31cbc5f08c890fd52f863a287ed053a0a4c34587090e1a11442848be09a3b34746988aad1ac634e26b4c9090c69359e3de8ab69acb1cbc38387eb0fda2cdc6b04d639a162a445508aa30b7a358c37086cf0dce2aa45538a830e962e3c6164d638e5e1fac3f6868509c235860be86009ab3032c2de854c9a6335646984d5f905a25926accd591495357639c8d4c9ab70b6c1ab84149ab30bbc6858a3319da257c4b2889d115220b41f3835707521054636823b0656355e3d88a609aab0c3c1c68ce9082e055c05481831aa704dc0688d5190a2219a6a7c8cb12ba1fd26a6c6e10d0d352e68c8a409a6334c4699cd1314ad34c66988d0b19da35346a58d329a9b34645604d4b92ca20b469688b311360bbc2a183e706ae0ea46a4cce9061e0e341c58c6d082a04bc09981cb03d60b4c5a8c0d116a221326a1c0e10ac934766858d43147229441778d1d159233b44af8965113a22a441683e706ae0ea4636841504760cac3d88a669a8f0fd41f98b129a8b344c51f4d439a1628cc5be8a4a9a8304cc5864d3f90a220e269ec09b012e18ea46fc86911be12aa69dcd19153934e65558a331a32292a69bcd1514ad34d651a8d339a322ada698cbcf147d251e16d8946830b06140578157026934be42d88449a5b25746764d2b972e34a6465895c9a4f0bbc3d588a312fd34963d68aa69a47173c690c4430a95347e68c8a369a3b346451c48dd8956206446e4d1b9a1a1f0268cc35f0f812df61f38b7d12fd345e4328af89a2b1b043de4d138f8234461b28d0f86b628a2686cd0d06a60d7c5214d0d94520d24515497f875225fa685caa30c1a2a82684c2f50655341e56085c1156d3416280850b0949340e1f183af0829340613b8c948a2f147428b8b1299ff2e8c03984590d1533f616382cb03c133ee13b8cc90e1133e6664870699ef0244283870f129e09e267ac6c10f8933ce0d2810699e306dc31c4cef8a161202655ccab19db0f9c3fc4ceb83420532655cbbb14b52e5e1f887f8950b143c3b489db811a18aa4ebc031005e0c8a4e9c08b010e18aa4e7c7830f1a1c1a4e5c1a50211027635e86c71591014e04e8052938f271c515834d1421271e1b1834b1429269e2b0817b0ab501a603485e7134d270e1478708934b006c4d249bf97d61f7c3898a5093770ed438989ad1732) (ReplayFast.packedGroup 6 0x1cbc3f84cb7876632da70bc4d1106d34ee1d4838c9a5f385c6768d2f1a3628fa697cd2f1a762ebc54e4d3b86ba2ebc53683f11b6534be69d86110c26166468c8a6d07e20d1458183a91a5d2fd617783b317e936ce1778db29c2f351468c8dca800b00141314d33876e1f84140838a80cb01946ae8d32928b1c7c4a24e1385ea2ff2708c3e7194d34ce0328d329c17134c0514ca7875e279e0db841691db279c00a8019002e242a032c8ed00ca382c1ab8ca6996717446594e0b946e28d41f38e04994f23b41778065076a382c55783e7194e226445188b116ae255c1c687f90b362faa653c3e7194e384c54a82ef076a0c3c05f8e111c2b2fac2dd8c731545384e55785c717d638464a58b571c1f1fe4706c7af1a15382e476806507ce38143e08ab71c0a38263d78aa09c0f05dc0944e058b8218345f589a3977e1fe2006c4ab11c2018c4d1800c9c07062c05781369c031974355867693530ac413148ed9352166403288ed146e0f9c1ab884393f626344e282ef076a1f045608dff12a2252c44e88b116ae0c3c1c687f70ff22dfc0ac80a91bc2063c4214dff85de0ed45f587e109a22d3c2ee815d02ca0e3447ec30f113a22d22eec5dd104223f2476c06507ce23b46fccdf51bf137f600b88f69beb28cc6878df49bf328cc3e08df58f5e28fa476c35711d937b600b893696c3372c53648ed8b320bbc1da8da111da3804001cda105de0ed45f587e10baa2d3c00187f912be25744b1889d116624245a68c6d071a0e2c0f28d3d107a37e2001c7bb16c22da46fd8613076a1f845a78beb0baa36841778df51042000c01b89af10d20cb409b88a711660e325b0cb611bda37ee3d789f49bdb36846fa87b71379368617783b51b4123b62cc82ef076a37ec700859905de0ed45f587e10baa2d3c6f688ed1bfd37e66f3888d1bf923b66fc899d11da25e26fdc59905de0ed46fd8e0192a2252c44e88b116ae31b41d8830f071a0e2c3fb87f903ca02a4159861316a937ee2cc82ef076a2fac3f085d5169e37b46fd8dff8ff2257c4ae889d11662d34636838d071620d40f28de7110a37f603d82629bf72d846fccdf51bef1f044ea4da1998225444a5889d116236826fac6110c260bbc1da8beb0fc217545a78837107a2be44908df50fee257c4ae889d1166379c1c64df585de0ed4159875307161c8445a889d13592d3e1778b4e9a7f34fc068427f839609fc13145158a2a18ea6f9c5730b16286a6f8c4570d19367e6cf8af89bdf157c54e4ded8f8228226f5c4570ab537a6228855a9bcf0bbc1d8830f104202a46f2c869026d26a603283e71352347c3d78aa29bc30bbc1da87530eae0acc55f8abd07161b5445a88b9113a255c63689ad0fc2078c0428aba83d70bbc4a8894b113a21ac458838d0716075c131805d03d604dc06283129bbf218c41a4c6585de0ed441d884110d231945f587e10bb2176c41a8b4f87620a045a7889898cb0bbc4a8894b113a22c46ef838c96d7098463249a98ba22fac4a58b570ff2184430987f7076a0bbc458838b05660e344a8889d11de16645b58b211bc227844d4883b15f221a409b80cd062615340e58dd69bc30d5c6f04de3819a0c4a6f0c7f90c261fdc159889d0b3231b41d8881d9bbe079440e4ddf85de369418780c5026d2c8629d8b209b6f18446db406580ca344c6eecd5d14ad376e52a874b14a5374e06481109b1f1fbc3f68745163935763d78a4a81fb198432f881480cb03f40328ac3146e27ec4e28599070e0f9c1d483571a3e24044bf8c6d1576078c6c787f712ca20b46ae8c8a9b1f363c6e8490187520f9c177889911622d5c1c6838b0fee1fe40c782b309f6186641189010c3101960328dd29bb336344098dd78a7214ec40a4dd583be09e26e9ca4106ae1f044ffcd9715ad019603289ff01f936ce1d48db29ba31cbc3434bef826e0e324ffc9ff17de37446888a3e9ba30d5c5f74dcf84c21c226e6c4410d86152c3d28b3e9b77210457c88351b1a110c2a94c918f6e29b25f7c59913fe2fbc6dd86130c220f9c64887f71b9a0bbc1d48db30f8234be17789d5141234bc44c8b0911620cb415b80af071934be1778da5061e03144ea8a09056e373c45342b7865a0adc69780f29b9b37343e08a6c9b9f22cc1c68d95071537363e08dcb8f6e2aaa6e0c54b08661a2a6ddc599192233b26dbc4ef0c6932464af889d076236941778965105a257445983e7075236a420a838d071631b418782d319212fbe3e08a3e93ff36d41ab89fe978703142a749ff9b6a27fc6db82ef13ee36ec30587f31b822fbc45a88c117861fbc1d38dc9871a371609585b297872f0c38882ef0bde0ea444f8dc5170e371e3d689969b830e1c3a487ed0fd60e9c64285ef18da0f5c44d8299052622fc6e08dc5882a0b6c6e14dc18f361e7c37680a309fa1c2a6ddcdb51b6e2fbc4af8cec9b6f36ac0f78ced0c1627dc3098db7178736ec5e184009b6f0e1c3f687eb0bde0f5c3f68299074e1fcc0f787491b8a226c45f84151b6e0b6c6e08dc29b8b1fb414c83a703d607940f7874905de16646d2830f018a36dc6e08dc305b61d4c20a88bf11660e345aa838a9b871ebc5544dc18dc21e6a6dbc7af154936ae6db83f51b5536de2cc8db693ff27fc62b895f17df22745f749ff93fe315a6dec68b132527fe6da8dbd0c22184c1f3895f113a))) (q (q (ReplayFast.packedGroup 6 0xd5c7208e4387ce358c6af87f89c832b4c5458e3f8d9624ca71ec89b117e38f242acd1907ce21543fb8965105a38f64d88d6a90ab34643a4874b13622b3c4bf8855159138ee6b583a91c73230445f88bd113a22cc5ab83b118da07ae1c681eb0715358e1d48d629c6f17cc6f54e3592fe2ac268ccd1915a508f6416823c9c67032c2a74d6b875235aa11ec23d15a538c656b8ad51c5f0d7c4d84e2d86c63842715c5d707721f8a714c3b7187b1c6c3f0492997221c4c61e8b3c8eb324a43ac4e1f8006357470f4e2586c6388e0db841a9c3f000c52b8d1100061f0452b4e1584323422707c665042a1a6242ac72f0da221543844e058ab6379e2168de189aa11726d9cd0f0ac5279e1f389e69893312431c4daf8b76157a6d5c1b701a1330e661868b0d0e1e0c3718af508b5322e29b854a920306d40b28636908715c42ad407d8aea157a032c5e90abd000e177806500fa000c4e2898d13f628dc6458ac3076a36bc1f3835710862a546d987f916fe1fdc6f08dab120225444a58957113a22c44168da5071a105c0c78d4d9c4606e2480c9fb06ae0ed44e28beb0fc2171c388890112fe2d1455d81e31a9936ce1ab83b505de257c4ae8965113a2534459882d1b4a2fac1c684170b8e17640c18de690870d5c1f385431b66210c2cc8e0c9b670d5c1f383b505de1fe44af895d113a253418780bf1c2936be001806500fa322c4064dab876a0bbc1ae8da11132228c4588957071a2fac0c785c718c9075e0eb826291fb0bbc2dd859b18e60e3405f88fc9b3f22741874c8b946e27ec4e282ef070e20041f383a906ae322c46088bf117a22744598b57076231b41c6838b0ff207ae5bf87f703ca063c15988168007000c6da807c80cf13542db4037929a229a001c067076a01f4177800307ce381469885d117d625444a58957115222c45ab882d071a1fe45bf87f7031e00dc0f5809912d6347a01bc03700720ccc3d889ae83d70bbc4a588b107160acc1c68951113a367c03f883b15f2223443481eb0a76375c09b81e51bc536a6343868b0dce116a5cccb9917d536861ae8be89a3f1ec44f44d1d97320c3a001c067076a01f417785431a3e183430983e71b520d5c6d0800312a2252c44e88b1061e34741c64da98c1a0d74001835d12ae20b46534c678eaa11a46338ba09a3f150c1f38e051a3e1fe26cfc02700520c4a6a4c5c117d5145e04d851693832484390481d86b236ca033c07d1b6a01f403280671b2e0bbc400881d1a920f9c1d4835705b6105446088bf117a22744598b57061e31b41d8838d0ff21fdc5bf815903ca063c3068753138227e46cf4d4985de2a6c55a8dab0c1a14dc2de83e7075225745be88b311922b1c1c585a104c212a4397870c903b16646a4895f12ba2594459882d1c1e22741778a9b07ce0ea41ab8da9082a31b41c6838b07620b4c40e4d498b320bbc6e18ced0c260f9c1d4835705b61fdc20a8753118222fc44e88b307620c3c636838d071602a40ac81e516a92b663d78aa680cf0bbc2a1806715b22ae430683e707520d5c3fc895f12ba259444e88b3105a35225fac8c712052d461ae8bf5076220da56cc54315b236bc4af895d12ca22744168b509c1f0f9c6adc3a91ab5370632e886a96a322cc17783e707520d5c20b8415061e31b41c6838b076206d416980a916a136be03e83e71c1d36ae6028ab495b3019403e8d4b06ba20041f382ef0ff21fdc5bf860d0c2627044fc8ab50752350c70f8753118220ec44e886917ea0c3c060813680cf01f46cb83e70b32150c0338d1f0fed019e03e85990a860e1c3a48dab1a3e17a463787f90c1637cc2d885b30abe156c26a842d1a1e038406b8ad9029a019c6d780869b5717a42cc85431a3e387c3fc812b0c1616ca6bbc5871bd535566398d0f0b65344e71285b080fb019403e87db10150206393868480fb02044af889d00fa2b0c51b8ac106be1efc35186c10d8e2aec55f87391aed01f66898a3f06ae01f269ac68b14172524386485592921a1a03ec07d0102344c54e8ad7147e2574464895f11de215469a8ab70a6e16f42d084a916fa2b24397870d1292370242ac08100fa344c51f8dab153901f60408d5510aa28fc55b8d4b06ae28244ea854312ca20b44ae88b312be227417783b107ce0ea46d48a0b071a0e2c636830f00fa04bc0998b5183ca2d42713c6cd0e721a1a2e1c5c31c4d352e4b2882d1a870f9c4f1c3a919d121566a580811aaa2ebc714854300ca346451a885513c61ef242ac965105a2574459895f113a0bbc68883e707522fc41c6838b082a0c3c141812f02660a9c16e80d110aa22524f1c97313c61a8c36286b9145e28e42c484570d121a1414f87e50e86350c039423d875208f2714cd19142135562cc854301022f3c51f8d1f86ae3552040c0811a3d389e09785a2810302046764e25834216da711c83b10d9388631d84c90c6d34be25487069a1f05b405c80e6810334bc17783870c1618346878a3f15ae2adc2f485b302560f9c0408e1f85de0ea4674838d1c3b22cc45f40818c1a2adc555860b16c228941a2857501022264584832b0f66086456740818bd231bc2af85b3017e05b405c814d061e02041d38b050fe132de1778cb69a1f346468787c09c371edc4d74d2f9a5e347a6cac2ef061e0e341c580c5031e3652697cd2f19da34d63068d349c33) (ReplayFast.packedGroup 6 0x197e32f8661102122862208b3f06221e944504e4f811e11f2726c65f0cc22c32725c9310ef1392632b87d30ca5391e16d896a9c830dec4b74dff825204940cb81c09bf31ca43834dbd888610ec5864da18e221c4c6de4d9d9092252a6bac5070b6d35ae2b7855e9ac71ccc39880729ab30dec6a2c0e30641346637684a699c70f4c1ea807296831fb43f583d307aa2d025e2c7ed0fd61a1c0be8bc499bb22bc3d54c6b98e217a43f787eb079e0f44271807298cb14dc6ac4c4d828616da5f4c52f09492ef62158480971314bc32d4b758e921e6a5b5c39f074a0a4c1ef4b51873e0a4c1d2489f85da0efc44f4b4f875e251a585c1950ca524b6103868692530efc1ab81ef1199245e487892c919b244444e86750f4e0c32264ce390bbe343c2d9898b0b6d10fe2f987eb0fde0a8421f807309be1116328865b0336027a21fc1791c61026e2208537013619ca20fc2070e661cc418f832302f201ca194c1e91615064e1e2871f0fc1059e33082f111950266389865d0d4a1d2c49487f701321a5c48c8c1f129a24bc3f084090ee502663a589290fee245c3fa86a50cba1c4c01d843f09ee0264497892d1222307c4a68b3d0ce62d4c5c887df0fc2107c26681670512064c19488d108d50ca626681c9119a2054222853b0f7a21ac50483291a3d064e01d8b4e81331d2c49487f509ee10fc01d87f7122e064c352865d0e2602643b888411046238c46a8b510ce62cb44a987df099218c42904b5189ee107c23549298e961a9432e871312be25744b08911183e25344988b3d0ce62d4c5c889290fbe1f8404c8289039213340b3883d10ea2bfc0f9443f8e961a9432e8713087e1fd44af8961122224c466e8672887f1a9421f89f50f7a12163d78a08887f1d2c3528713087e1dcc2428b53121a2cb45ab89530fee10243f0443f80761d2c352865d0e2624bc496892b122225345ab8b3d0ce62d4c3ef87e10fee0a2421f8167122e2d3e41b8b4e8a3715bc2ad448580761d2c352865d0e261dc43b9851b090a19cc4868b2d16ae254c3fb87df0fc2245c5a78167050a20da48bc74b0d4a1c4c15a82ab1722245c3b94105833a04125a7c4f703262be2502c0c105e60c3a4e8c55f0ac205f45ba49bb809a128a4d6c4531085266600b8019007d23f630a8ba0917300bc0198564908f116462648178a6e168a21ac8050fdd0ec60028df8847b36d451f41eb86b203420f2c6b9147107360e681f4800b211c70f81e5047a07ac1f3800486bb23cc4a5400586ae0012042c15d0bb9001604283b106ba10d400288bd1c8d00165f585db1c52176441e888d076a171c17788b116ae2d441c58e4100090d7621a808506b910d61778d63169902164dd83b513fa10d450086cf1c8e230445f889d129a2d143f081e3010910d6358874b19c602621aec62f06ba0ec6724895686bb0ed45f58dff117226e447e89bc83d708f41f38a05133227441ae8357076a0bbc0f583b505de2fac3f085d90bb62d3c41e883712421c844d6889911622d5c1c5838d0fee2dfc0c782b315f10d761ab8a0513a20ed4177862f06ba07ae4a8894b113a22c45ab8b45076207aa1aeca9b140a26641da8beb1bfe23f4554423d9a8a0ed41778999140a0f9c3fc895f12ba25344598beb0fc234cc1c6835702ba134441e8921113a26b439041e5908e387c11e8d191c5e205c21a81e506ba2daa21ace2f07ce28244ea899d076a0bbc45c8aab12a215ec2b7889d144a368454e41e59c5e0f9c50489d5133a0ed41778b8912a2252c44e88b116ae2d445a2830f071a39045bf8a9d03ca063c21a8af8971338bc1f38a0913aa26741da82ef0c5e37fc5a888991b422dae512857b1555205e1ab83e71a3238bc50489d5133a0ed41778b6b0c2a185c45c8951129622744588b57168a0ec41c58e4103ca205a45cc6170c2a0ed41778beb1c52166c2e585cd071a20dc45c8af912ca39025b5cd191c5e28244ea899d076a0bbc55b8b6b12a2252c44e8b51061e2a7405f8e3896d734647178a0913aa26743178dff16a222f46b54b51876a0bbc4588b57071a39045bf818f18c92836389877093b30e2c5b587f6886b211450489d5133a0ed42c08585151a289436480c116a2206438c851b086a1f846358d7490df20f44e048559172255a423c855108e36d2415c82b10dd26c61ac8be8908f21541778e1f13622e244ec8a0d15aa0f9c1d48357108d2e261778dc3177a16442c185791522286c1d483571c8e2e246d04bbd9b86200c30583871c960d5c5de8d63913622fc7234bbd977a185c30a83b105de1eb41f383a91ac631b445f88bd03ca22cc5ab838b1c821fdc3a58263139a28046ce4bbd87ce358c3d688bd177a2aca725c5e30caa1fac3f781751c8b0a841eb4e43892210ac22e4e398bbe157a4d8c855136235161ab8e4293630f9c1d483570ff2257c4b2889d115220b46368415047634243d88a6a914322842a748559a8a21541ab82ef1361211e71c8d6281372cb44234099813602643bb4e4187e61d4c3fb4b6d8e862db271ec1730cb538c62f9855e90ab38c41ab8d1910aa0f9c71e423d86ae08f47218ad2847b0d5c721835707ce24cc3fc895f12ca227411e4de380c6239a1d9c2ef0766378a71dc4430e2a366a4d8ce411c8a26c44ea8a0907ce38ea724c82d1c8f0f9c6b14e4586ae2b4c6078a8a9c83)) (q (ReplayFast.packedGroup 6 0x368e58283d50fdd36862b186830649363e29785810ca12ffe38e8bfe93d727ac00b8015003224f26bac7f716fe061c1568af893bb1b643a3467b805600a433d496d92da277441e4d6389da0bdc40c4d019aea16ca4efc9df002e006400a88fe99ff0bb41a1832a99f705e40734cf99452294c5218a55128e2912671caa71c2a29d2664c4950a692d0616c8b12801f003c5a04c6b801e31aa663c00f19c52666007899896db003c5b64c99801e358a64ac00f198d107e007841e978b003c5e249d1801e274221fc00f087d100600784009913003c6c74c87801e368a641c00f19fd2f860078be098df003c67d4c51801e3402044c00f0111274e00789d2982b003c67c4069801e01a2043c00f010d00fe007803e8117003c0454041801e0102021c00f00852f9e0078c889747003c5d14bdf801e321a5ebc00f19292e660078cc8970f003c6414b5b801e2f9a59dc00f170d2c760078b1c963f003c59d4b1b801e2c7a039c00f00e52c660078b18960b003c5824af1801e2c6a450c0cb036e25ec45081111bb220cc025489f868a227a4cfc4e308b9266e2c48120932f135425f42e985320ba24c9c16f0299263e149870c931317cc40287ea930b0a4413c498185220c9249cc171029d0ca61a487be8143003c0508b0507aa0ca449b872f0e52008449c8af111f124e61a083670642037c47f48c382f61b76190832506f20832194c00f00821ec449e80a1160a0f5439480210e6a1cdc3978711010e022401e840505d20fac1948321063e05ec0b6820d0fde2de412e880311d21a8c36e86f3127223ec492874b0a3e3142194c00f07aa008447c8043007a022c1bd837911fe23dc10682db0d7a0c94072817b08c21fbc40187d7127214cc24f8e25124a392c46141ed888610ec19441e783da079c586497b83d20bc4188497797322d124b9c7671ca91b0e3bf8656821f1b0c2208b5b021d22861dd81f10629008e022802289170264010410f83de22843d38b3e805f06dc087402388ce122a009c5d11cd21ea4409400f9cc6003a008c3ef1625003e009800f002224dc011802f0f6a265a017c02f1802264a4b4c5b10313143c3834187830e06243fc496784620b2c73d493f8e9622ea017c023005e1ec44cf48bb85b60efc64c4031929a22fa017c0130022003c01788f71ca21efc1a0835f1cb900be008800f002600bc5e7890a805f008c017803111730dac19142a9856a0aa23b7c1d103920c32154c2a9082913b617c853b119510de31e84ed0a450b5e0538b0c85a710dc5864023802600440078023127d01ae3b7841c8047008c5eb8977005e00c4019c7d1064500b62f18bb08047003c008801317ae25dc4bd802d05ea23a44cd893b05a600bc01883eb0046263c191832518de0e9c3f18957105a1f0420b899f036e3902011c00f0022004c5eb897712f600b417a88e9133624ec017803106460c941d38023004200cc6d087e0806725ec1f582d317ae25dc4ab882d0f8210544cf82db06f225ca011cbd712ee00bc0188325074e0c8c4bd83eb001e0044009802d05ea23a44cd893b05ee0be43d382d312d2259c011806b0fc625444a58957183e2d5c41687c116fe1fdc3fc8417082a267c156860b031206ac1bc88070f5a00cc7428af90cb223dc47d881517be14bc34d8467130101ae5eb8977005e00c4191897b001e0044009802d05ea23a44cd893b0b7622e44c285c711760b5c4cf837b100e01ac30d898880d7004c007801112f60bd4474806b0caa027c4ebc1490b65266e0178031079a0c924b7c43b0a9524fe49b82d785a61f02016c02d07d625ea016c02d05a72f5c4bb834113ad00b65eb8977005e004c008800f006225bc45388ab1152243c5ac891d11821f044cf8323064a0de41bd83a711ee23fc20b841505a60b6c16b81ad036e06c44cd898f1d0a00b43d688fb0066264c32e893f12d2259c011869b0d3213e457c88370886380433981e709a2375c2a54033806600c4370868892df004c008800f1b8e24dc5eb8977005e004c008800f00620c8c60a896f06ee23dc3df86c11ca2264a6e3c97b06562f5c6e389769d13171c3f14e878a6e171c2a64e8597ae25dc4bd8dc7805e004c008800f00620c8c1bc8dc711ed31ee28f8776927f31ec49f4d39877634e2741c3bb061a0a0c20a4e818ba22faa73fc5750ac139f643981f489ef13dc34b4bd792f6003c009801112820d0c3d787b3126e23ec5eb87be9cf70b0c3844e79859a101273bc3bf07d60bb41a1895f12ca39d644e88a9105a0c34195823b1ce5371e10c8dc69ce70efc20a4d17877a345a5f9c34307c62fca0cbc197021139c621d88189cdf1fe45bf86189cdb305449b4e6b84ea0e92734c3bf01961744733cb99061d39963d789409cc71ebc4c448a183de1b0c4504d1d9a3a1f82728c03300621a8c34443f987f20cb40c887f8987b0f1461e4c6f98de263a5ecc60d0ff2168c1f0812b073d00b6019802d0d4639445ec4e618bb21f7a72fcc13073d2f5e01980310d461a9c5eb4e5d93ae25da72dc3f5197539660f48dd69caf0ebc3f04da1806600c46d04e5584ea1c22637c0130022003c2dd85d118de24fa729c3eb065519a64a687df16b2232c334854a9ca314bc2534a0f9ade21c40f942438cba086468488a71156243c41488d9123a19cc121848d0d321c441688513141d) (q (ReplayFast.packedGroup 6 0x392e4fb8e4a9cc727dc7314e7b93ee39ea747c9f71d1d3a564fb8e949c8327dc7204dc793ee371a748c9f71d21003e4fb800e98d727dc6354cc793ee331a5b6c9f716d932664fb8c98992b27dc64a441f93ee107a5e2c9f7178927464fb89d0887f27dc21f440193ee1002644c9f7191131c64fb8c70990727dc6414be193ee2f82637c9f718dd31464fb8c50982b27dc60a401793ee005a00ac9f7002900664fb801897cf27dc5f34ba393ee2e8a5efc9f717bd2f5e4fb8bd6973327dc5cc4b5b93ee2d6a59dc9f716752c764fb8b1c963f27dc58f404f93ee013a028c9f700a101ce4fb8072963327dc58c4b0593ee2c12578c9f715e124e61d1839d033e24e27c6c5390a762bf27c5c7290e153e264fb85eb0bce01ca502c35914093e1e4fb8cc70fda3e1614f83249bdb27dc00c8dec9d1b27dc1038e8c9d2727dc7494f83853a3e060be83dc9bc738440188e56920318d44808de29eff27dc58287088efb27dc1e883cf072e01cc58e84b70b691b0e3be86c29bfb27dc00c8dfc9407081c5014ccb834e332a204c34504321aac32e81ef0cee243448a8b091106228c195823f08120c327bec55f0ac6160422e4f7b93ee17c42fa80729ef3308476b4f778bce16da7bac3eb0ff902864fb801500320282474c70d0e0e0b1c13c485993ee005c00a801911d1213e42788589ee727dc2f685ef198e32526d1c9f71b461faa7b8c17b06413dbe4fb84571bd61a1434489a709ca0a7c0394f6d84321adc34d4f6b93ee12dc03985e51ed304f42d9419d83f633f2080c101149502ee0ce80ba8f2319543c886529ecf16e47b2c39b0e193d8e0b9809e9ec30b3416287089ebf069c7ad4f5d8b8e1f7a7adc19f0b653d660a183a29eaf09bc3844f558d4e294a7a9c6f11e293d460268ea885b30f0416c84149e9f084c76b4f4d8202021a7a5c1a301793b6e76d8f4993ee09440274f4786fa3352705c4fd1c153d1607a8086983330643ef4f43813229527a0c0b302693cfe62b8f3d977e395a79dc22704b53ce614e839c83ab07541314f3793ee12f425b8143029601cc58b80889e6b2914799ce571e632efc676492796ae231c3fc87f50b420ae427a89269e5f10ac2984f2d8dda163424e4f2b948a0bd45214bfd86862ff244fca7d14f228b453d889f14b53ca61a18357145533e652283af19f13c9e2dc85b102e20532792c06d0c113c8e53e871314f102ee05d814c9e430d341f18ca689131aec22084889e3f1aa43528a8a933327dc00a8998982f197460b4cb399662a542e38aae961f14e40f48b0e89a713f426985329e3b0f6c2dc85b102e213843044825836e2094409402f81960d6401741c38382070c0b9804d02493c6e0bc83de9e3327dc00b8019002a24ea78bc4a3094a136c2304f15809a0972757c2cb190d39a67348a1a990f27dc6434ea18d523a82002c23900093ab63548eae80070c04001460393ee05b403945ff8bfe01bc3014d638f4e358a750c65d1d59245e35d891683cf00a40f341ed805207b21d8c3010761330e3938cc2895f12bc7504d83932a360a789c387195539a61ac8e689a730d5c69c48478e76211a71dc6bd1c7533de2878cf6928b1aac4a24f118ade38c20ebc28103ad37561618dd49d971414765498583ba2612082c0bb02093c3e4fb8017002a006447d4f0d81ae02f25c5c9f71715321e00b8c869e17007c1054f0984161a2a783c4570ac53c161f087f6988b0d0c6224f038d3a1c22780c7a71ca53bfe1e68e1881cf006c0734efd92921c2277dc3b51a393be60658347061d3bde1d78e469deb18445d04ef381c60ddc1914c199832252a778c3b50fc13bbe5d788ec9ddb0fac67f4eeb817e157a757c65d1d5d3ba60ee820c9dcf038c2b14ee584ee1c2265acb59121e32d2771c3770b12038c66a489f8e26227a155c417083a0aac16e4cb5996a152a5c2c8c90b41198633081c90ce90cbe1978b8504813b8600e80e69dbf313c3fb4edd8ba21f7a76dcd19177a129276cc4d1099618f2142c28505b9145630885149daf197434c401386b2004a76ac71710693b4e1f5865d0d56086464686989da31ca43f84ecf8432246a766c60d17753b2e217847c9d9308dc12a4ec785da0c3a762c7690e113b0e1e18ec18bb61f8a21ec5d9087a152a73bce7717752d0616a8b408cd316843ef84a90e221c1a223c669088d3afe3d884049d7b1f2c1904bc992be2574477894d1792152a75dc4bd0b613ae60d684169d6f052c1d14de39bc6148a75ac031082d3ace3578c029d63052c2db49178a3e11043b889170ce53abe2e88ead888219cc755cb2d12a61f7a754c129024e02dc0844bc988662f243ef4ea781c6157a752c22704b13a8e2528bbd094d3a86398844f0e0e14342184e9f875e296a4eec6d313b93a761e6839c9bc32bd46f04e9b92ca20b420a4e9982f614d470ec01d01d125ae1f182f512d638741c54e9784ee1c32747c323063e05e47474e95863e3a4e1e483cb00e53a46191831f0d0e1a240bc84e31d1f0a840394a038d46280c746c41f0d0d2c5e37f829f162e2f5a745c275073a0b343844e858fbe1f8c38c83b9106939ee1cf83a502fa0a4c0394e6386f20dec0274e5d8cd61c8244bc89712c5394631381470b65392e272817d00e5362629e8d889c83371c2fc8bdf167637661e787ec9b8f1fbc3f583d11675) (ReplayFast.packedGroup 6 0x1ee2837d06120ce203c8374cf999f22962838cbeb14ad41be7b986088ad7007425e856aa0d71794039506782f605f419250618f7a409a811c8090cb206647b1840305920b1415f82a307b203547e9c1e1011114461b68322872f143c00c433b80ce0cec2d49023034e100a19dd06100ce13847218397092641ac2ac8f8908920cec1ff8f5b0f6214427adc08f011a31847ad8dac8a231444166840299cb09b467280168a233d84288433b9f1217a42ef86ed0dae1bc47e98c6104da0cec0fe8e1f14f229fc68a8a2c98c3068c83345118a2236b400a893711f23184010506b87b614c400e856aa0cf067c832c0bd010d35ce5688ad71ae6290270ac8a90f7e29fc51f8acf1c2a29b21cbc4e108c6379c22e85eb0b7200741cb506180ce41840d385a920461edc203506180ce13847219061092a1edc2b681a31ec2101a830c4e108c6379c2f585551ec93f4e201880b0e7f0b3439f4f658ada02ec2dc456b8ad616e261dc7bd155515ae0b88397833e0532033c6a31fa6419403386811ec230ec2288f5f08ae11641cb85070116418c37086cf05d61da4384826f00e61f1c2b587cd0c561e1e71e855e872f3d8459782d70b66022c13783970e120a8c3c38f5b8d3a1da261dc0671ec241947e986a31eb6069c2838c3b0dce112c82b4c3b9eb6069c0338f611fa61a8c82987070a1e006461d90629eb7019c7b0868120ca3f4c3518ebb165e16c47ad808b096e36a4830493b9d260c92033d06512761fc41e783d1072e019c039493ba0ce3d7c832906b1ec2141c7e986a31eca112447c808b127641b437686db00420264787506d811641827b2cde71eca16da835cf5f20ca3f4c75d8b2f05ae16c41378de70e12022404586a320d24182833d0651fa60f6c8108eb10b62419c383850f00321a8c22f808b20ae41a637686db0ed1419e1668af5011141967af8f610805418e00a905698771b8461d5059a0a6416422d50618f7a37b282fc5b10b66379c80d905d892a157a82dca7f14ae33b41778d9f12bd40e65648ad720722b3a82cc07111d1415e3de89368a0f00542838eb0a0ab4094813ca7f204e28fa829c4d5085a116a828ca6119c628ca827ca7f14ae0bbc1c6504d94ea0ec4525504b81b202f269dc2ef1a750cd6090833502514126405879f0de9411e32086430f3d40ce8198ceca08b41043cf87d31015410e1bb8320a083124c26d80a2a07f0d6c1a18a6ca07b05bc05d501b8172406a81dc673165a29d44a98e56a073026456950378926136c231503580de01c41ee456783fa0a8a23dc56708f540ce6af8e2ca0630b24817c27103c140b67dd87be9fa73f4c7b08017034e3d847ad8016a0571fdc55490298e962a9a813c00514ad409668687be975322cc5d45023859a1c1a810c1a7033e16d27e9c4bb0e0e3f4c2d8501da03a407e70f8a80a03b387c53c8a7b013229f280dc16d029906262838188a0330bbc5d45017824a049c0b980eaa02b34443e250138f7a2b3a808c2e710161e7a19dc1e106761ee27d9c3791f65403e1bc831ea01b2b2c5688a4114de2964204c2ed0811402e11a81e0a013203c3f5500789aa3a5a802c3d100e5400e26d845aa0030224043808b186a37b27fec14302f20e8a777c019002a00f40bb817b02fa26643e083410642047c777456b82861edc3d785b30c4e15ac2b480151bda3ff47ffc405073d3ff600a803d1d2605d40bc88ed02422ebc4ef4eef9dde277a245c48b11f13fee03984b718293fe6384872b17323d667498f589fef0b242024b0f967e2c842a98b0f0a953fd61e987410fd93fce2f48db89fe31e7c3cc82bb051e1b941734de1982a2e646f04fef8a963fb629b8aa09e7707e479d4bd18a5e2f427f5c6e51d193f7e2c08fde9fd30bf44244fe78aea3a9a7f2c5751fc2038c2af84e117ce331c7f1c203064d19a64a688c90cd135060978d409fc3038c73f472580c6248c3924fdf8da23dba7eec3b51de23f6e42a838c9fb312f43834fd7877e105a7eac2eb0cb51cfe15f879e886b1fac39f84349fa7143c0d382cd002d374e0d88dd285371e843cc829b05cd3f4643988389f9f12f44744fcd8032005400b894090631b1c51d404b908220c40254dc591020e342dd8dc49f9701cc22c855a86d30da43e14fc98b0a3dec2af4fc784123a3c3454f6b8c3e3daa7e2c75f1f870b8c3ce4b8f971e18e2194c6a706513f0606f83209c2f171c2d34d758f2a1e3415146958f6e299a16bc5b30b62050c25b8072850f0fac34a866305ad05861df88c112a2257c739841715fe2fac1438d7502c2385a7dfc3cf19893ef61b58e8e9f770d9c1a78a14961b2d6c39f876f8fda1fac2fd8cc685af0efc1a182ed0fee257c4ae8965113a22a44a6882d06560cb45f58aff1d060c3c3b7816509a20b5a1dcc393071e0bec17e83b9076e2c327dcc1fb0d113ede6e7838a9f6b13543864fb383f20c7a7d8c7ef0fd61cfe39f8cc69f5f09cc00b422f845e089437d4fad8f2619527d5c3a3033e053a7d4c7f11f4f0f447d2c3cf00e53e8e3f787eb07a22db27d0c3eb14c13e7e18f8381064939064028e409f3b09dc0f04f9b86ca28ca771ca53153228ec5108ee315113e664ae8f979166324a7cac14f00e6067c1e78f9384d60e727c8cb050fe13e3e3ae875f00292c5e58b8a390d6a2b1258bc6a70d8228ea4fbc9f7162d))))) (q (q (q (ReplayFast.packedGroup 6 0x416e53f8a3f159e2b4c5a78a6ca0472bac52f4e2f954617445484d93a0a641648418016961722a445a49819fa207ca24bc2f514d90ce64c08cb90672125c6898de7092a124c3f5880f0c3e2c2c2d94497930232e419c86a32136408c3f887eb20be0e9c321860b0c3a38e405f8eef02f212dc6f38073198e125c14c829d0526364c37b8f7f1d5e09541a087bf20b5364e4c08cb920461fc484d905f0fd6190c71c8eef096e331c30e8e2f212e005400b8d92a047260465c846107b601bc03885b720460532816d02d1555426e4c08cb90672402205bc0b7007d42563d9862aa0db05347d7850f0b6926064c0833b20da187c6b985b3092a124c585506d8672260403386a3212a187430d906d0dea1bdc24a84970926122c19d908307b6122c84184b72072157c83d82cb05821efc1a08255213601cc0fb8089016e427619f87b8a13705cc404865aa0f7420c25b84910e1209a483d50838e0e0b1c386506d9302425430e833906761a8c8418e2f0dfa12542299097002a005c83650998f6a24f284bc76709221c24134907b0abd42564c0833b0b62417c1ed498186721a8c4c08e2f2119424e849874b14d62e5c53e509394f62e5c534448b802a3c6478780170915423e134908f01114246385809104f1423e11181e0a11b1ef481c508b83ee0782844c08d0ed23caa7adc5b10976157c82f8f5b210f02343b4432995962b44537832914b1421613487089eef051c0434e2f8dbe33648418de708ba35cc3838f7700de1d9c0d0835293030ce437b9083210a15647c486f71c5e1a7438482931301421619c86fd0dee125484187b308a64214717855f01ba039434e89d31b5a01ca717ce1f204e28b45228e2f14f9421619c86fd0dee125484184530abe1a747ad508399b214c423083db00e21c346898faf11d14206101831ea0ff202432b8195013d41f6533809914d541e67788a4e86730ce465c9079181e1bc403784d51ae616dc6898ceb1f1e1c1a83cd075092a0ce465c8bb10fe21e0c83c845300ca331c0bc83d705263dfa822c3eb14b526866c8838a92670ed41c844919f5e1c2219cc6a30922138429885591f120cec22e8c0f09261b5c499808d208a41fc2d6870520fa0ce404380bd134203fc07a8384867307f40f08323067208d283fd06f010e051c2dc9073834a02f2837c26d0e19411640590449267202c822875d1265411e1b287c0a08b270c3cf44918922303c378806f00e2135422f8d730b6e3bbc6898ceb00363e3c38582790abe0244171904720893cae09e81471e5601ca7b3ced313d5124683a86d7092212548378f671a260f6c2af90730c4e1ee2839c5b302da02ec839507987b61c1a837d0750dae1254351906f08a6157c77787b71ece41e43a487050f06420430f907d01ba274c072907f00e5420622986a30b6639b430180b9010e41f483fc1fd03c2084c3de8a7f15922b3c76b8c2118ad41e63518f5b0c3e41e483ece1f202a29fa7b3d075092a41bc2af8eef0976114c3518f6712671d7c7c78dfd126637b27b3c70920f23ebc83d82691ecd41ee039827901b6022283cc0e501ba01cc6d6907791ee24cc49b4eef8b623bbc2db50759bce1be43ad8706a0df11841ed806f00e216c42db8ceb2047006c4744f67802a364e6fe8ded11da364c47c4f5b8b66417c30180b91e5736b40434f0398ea3caa777c1a1203526961a7903f1485065e54083f114dd04a609489a5032e0492736c49509261942727c3e714f135ce6f3845d09c216c265cc5e90a610d4e00a814c8677177c29841bf95ae290453783531ae5019e19d8397037e0cec03384e119ce393c34086cf197236a2727c06709c206fc673833b08c211747c486db1331339e37086ed08b906fe19d81bf072f10b43868f6115ea0e6c2dc81a7072d3396533834914a10cd6137870c837f0cec03384e1037e3e2419a8c0f19ca1b4c4cc4ce580ce06fc2708335181e0cec22e86df197326647c44c0f8dca1bc422e4335866a019c0df8f890676303c22b89df0df5303e033833b037e3e2419a86f713bf09bc781433580ce06fc2f4833b0ab2339c36684570bbe3e242f58c0f10163bbc65c87b900a60ff40e0833504de3394386870909763e3c73689de99731edc65c8e4f08093bbe04890410e7d0416082856c99cf019c270845d0dae124c72181bf1f1217a42ef8c0f0676202c39f8cb90f720ff41378ce50e1a1c2425d8f8f1bfa23e468a893699731edc20281a3034e15b20dfc067181e0cec27085310a6a1a0424886d10dd61b8c0df85e500e626667b0826f0e121c3425d8768837f138465c81be867b022c3b441bf9ec233240df833d09763d9a203c39b0b710cf67b087b90ada068c4cc41bf87fa06fc19e84070c12339c0a1817b0b720e8c05e84bb04ee3bbc49b4cb989c2419c3048a71901e003a3becb1d079e3222203cb1d0efa32e219dc0671ec2101c19d87b107fd15ae70f8a74880f007c2b58cf7034e006219dc0670676177c538433b80ce303c19d8f610d02138435185350922124c36886eb0dc6332483785e50bc601cc2039061204641d2664c5a90e0e143c3b44c0f8aaa3322538c33b0d02019c83784570ab23e241ff8f6120ea29c43728f5b080529c670f8a7f145a2914538835f181d41d619b8322a0df1a0427086a30a6a1bac371906e880f101c0d190738ada) (ReplayFast.packedGroup 6 0x3a4c66280728673065c03385730a620ce429a411b864a046c18f4573832e019c2b9907708be430c37686db1d622e9c85f50c5802e08b4138869d059d430e0cb80670ae6430675886a31d2e415a85fce97203942f60a4861f0b6941de0cb80670ae641dc37086cf217141de0cb80670ae641dc85dc69d0e0d40be8178016a0ef065c03385730d4642ec3728eb11d2e41da85dc19700ce15cc85cceb1216f3a5c0458cf8a123187467cc70721061da2675c3990e190ce634084551d260ce22b9c4d507b63a4c3408339873a0e7c49d826f0c05065e19c8993032e32e4249c7c70fd5065e19c87ad032e0ce467c899309261bb46738de700de01c427090b30ae616c42db8d1319d618ac00d80910eba42da4edc09113b5124e0cb833919f2264c2498de708ba01bc03884e1216615cc2d885b71a262a14675862b0036424285bc2790e1542ce777855ea03b022404580870915124e19c86f3032e264c80e833919f2124c2ac889f1f11417e5688acb15aa29045378f5b8e963b4a44fc7cf216a0a74190449399f2114c19c84950abe039403980dd032e264c7ad87af13a62a146d64197867233e44c9833b0b0638e40cb86db0925065e19c8cf90b0638e44c9833b032e1bb42494197867233e42c18e3913260cec0cb84939bce3bba0cbc99306721bcc2498cf908a6160c19d8f5b0c161ec4655819712be22a4859889e89270ce467c85831c7203944c9833b1d4e124c3e3844499f30ce44c9845f0db61bb41ed8531105d264e19c8cf913261f1c7f94cf986721a044c9905f0ab242d467c41979e062a045688ad514822964537819704321d2c5818345184942d63e78322a0bf417c19c8cf98dd21b3c37087af19f142ce1d88a53145232045214cf98f6233e41d88a74a0bf0ce436786e120be20be8418969105d417e19c86810dc21b3c373899308b212ec17587cd0f5e1f1c3e7855f1d4e0c7c072905f07ba11142d98293150a1c224c9c3390dce1b3c37085351325227e44f8a44a1272b1451d897f14a5418657b8672806f00dc4404e2f91322c246404b4f9c5e2ab2538ca37169e29921a9c325063e0dec07443398d460ce41a990930bd214d437586e320c2178c5385093a12642c604190af8f662aaa856c82d1ab5424e1a985bb06721a8c84986e50f7a29fc5678a3f15ae42ae4408951214f22a484bcc8116c13cc67988880a1270d4c0418acf15a61d2c56b8a7f0b7641ea83fca7f20f7220482acbbf18ad39b63a58c56990308646404e478fc60ebc5f58a4488fb186c2d8435386720d4c23e86cd0da6020c51f8ad314fe1fc41d382db0f6a29b4723896b117a09845ab907f0e1111f619c83530fd61fc482a86a320f61b944c9896908fa203c7368c3aa0ff1d2462b507b8fd61fc482a83a70d021a8c37d8783139e1c2426a905304c20a4c6638c8302de16cc305901514fe295c1f382ef134233b282ac6a30dd611543718cc720c141062c28ea69ec70e9c05f83249c7f3d8c32a4b2594fa0ec452a47c587ce29ea321d0930fe90d4e3218339164a25a43e286e50dc61a0435183528c8741fc19c8b2512d211643e286811b26410437286cd011a08d46c98d130d46202c82a87050c8616cc3138c3a8c87051c0f0808686a70d4c8208e3f101641521a9c9691c7e1c2424883530b66190c2af907b20c5190e321864120a90d4e84b8c8304d20d4a852c1410b6538fe3af8f8f002e37f46f68e3f124941663518c3aa0ab3fc4384503d98ae29d26c9c61f0b663cac0ca87830f0a195a592c3390f8a1b8c82990590e0e1c343ae8d131f5d1f1619c86810d461f1483f8b250da21b4c66c8d931f3e41526c9d0531a26364a7cccc57208a1fda592d07f0f8a0ce434086a3214a1bec4c9845912d2429c7cc903d164a18aa851c0e10abd2c965928569002a157c84180db20f601cc38282c1054540f685385b3164a00540a0903c964b42245924f99a11e0bac8518f98a15303847e44f9990123e642c28650a14f429c3dc4969897625a2852c3390d4641fc37581bf0f7a416a844cfaf1fa541fe351906d8f6e30ea82fd089203540f6039826905be0a8a7ccc8090b66195c0b5907e9d8b0dac18f4e6d8c3615bc81e4993a0a6116c82c87070e1a420c037801b20da023c3b447c59d8a0e9c19c86810d4640d41ec89930da21b4c22d869d0e120984149807301ca0c8c1a087c514fe28fc5698a6d05b625aa574cfc90709264e81a8ec506721a04736845b07b240d41d387b9214e264c06e855f0ad216cc095816f07ba0a4c384874915d229fc5368f9918ad264e4c98d0120bd2c960448b249cdb202476283390d46115c73690a4a07b16cc81e856ca14f023c84486270b6539b673690a38c361ee2847c4bb0c3a16c282fcfd31f5e0a4c82f4fd38e123abc7e987689d8b1ed41ec903506721a0485190a708b61bec45c8eef02f2037425d83dd0526423c76250a78d46115c852c7bd14fe2b5c5608acf153a2b4c1f3874b0ba20d7460950a387b240d440483390d02428c22d86fb1172155c777817901c612ec1758444a1470f643408067092a124c736865b0c3e18740ba83dd088a0a4c288836d0e12044c757833ea1430e2c0c68136a13f01441c1825493530e444d4838c964b37b459289ea92eb2d344ba509b94ea29841f19050a12f01b40a0905f811209e269ecd3d13f5)) (q (ReplayFast.packedGroup 6 0x3ce41054ae189761d743834a858bbe156a4efc55b0ac6038c2ca49d38eae21024c9c209127525ce14e8f888db701c479246cf853a0f7a0cbc29d0741019e01087ad00cd053600c81490b71019e8588021832e1b6c1ed802109c2118436780670b7217bc00e8973029a023c67c81970db60f6c01084e108c2019c58e8b110526277a4b9c1970db60f6c0108067066a2c7224acacf147e25cc5644067804213840cb86db08c21b3c78e85e507b616e400e8463092a40dc033814d011e065432c89cf19f123ee1df8a568db7008427086cf032e23ec4c9842d13a61b6c00e85b902e22a124e9c8fb1326007401089d30bde10b436785b9029a023c67c81970042274c47d89930d022c746618b1105261fb24e9c8fb132600842dd86a315ea1d244e987bd20fd019e0cb802109c2019c61d8ae10c1130ee2f2890b00e5303e749835291f70084270806711f601cc570c1431cf523ee010806712151556518821914bd065e36780210aaa17ac47d8197003a10b42dc8a85829a023c67c48fb8042019c47d45558aaa1b843768de7004213843d786ef19ce177c2f48f890ab216ec57a8b11066a1d241498291064a407c7238bbf2079242e48583348aab00847c485eb0aaa1b3c270905915c2390c542842d066a3d925b5c043007e15b2542c02100ce2a12570c02100ce1144542c19711f723ec7c4870d121716b45a848fb84de3e2236dc6e10dda118a367c6cf0f5e242a367cae11216008427088fb0bc617a44ed86cf0db523ee570890b0042138436788fb13b62a1436dc4630db63322542c8fb00423e2454284490d9e2b8430585bb15ea2c443a4826f207a25744b1894d121227ac5b58a8f185a2b525b5c7df1e623c8a542c0210b56019c60748fb8d9e00842d4833b210623ea367cae1121600842d486cf16d62a143834c0f96a2065a5b5c90b0d9e2b8401085a921212b8648587af0042242c37084e10dda118c2ef8f890ab21bbc6738b1104de0a4485a856a93d72b0c7988a7692e71024536492992522542485c973004216a43519083121630ea4efc9cf0fd9274e3de8ad692e7008427080670b5639ec0cb493d8b163a9a492c5830d39242e3128627003123ee30e861f00311b7e53285d114bd1a767d6865280430084216822689271fc42268fa487330fac5364381869e2b82113cd1312d2420c00c4021844e065c36f8021165e16c42d982d702920e6414e84d519ce12ec0cb849307024222249c4d519ce12ec04488fb0e11008611384930dbe065c34e890b00ce065c01085af07b6379c24a855f02f22daa485c067032e089c01086e70d3a414c2d783a504de1f345b5817913a11b7e0cb80670fe21b7c66282d691f71da483486cf1bcd1b7e47d8067032e3274113890b0dbe3ac43d6901c921723ec0338197044e1b3c36f882e91f7019c0cb8c9d044e1b840cb86ed1bce3ac447c86ef11ee1b5447d84330042242c0f78e01121a2d5c6b9860b19ce01c4037893c844f065c01080670d46089c4928067032e089c4b986a313a63ac482b49d380ce065c36f822692e73a5c2d789f0927b30fc7fd49258d3a1354020c69d0b5e27c41d2826f04ea01cc0bc804120e6141a020c937121601043df46fd99f21b7e2d7839e8d3b33ac2db4227844e065c03385b10b660b5c26a84bb04de1a74607839d04de0524597829d1fa51a76010819705ae09bc2d981490b6212ec03386a3073a2cbc14e869d18a233f400b469da02a24da2b9c223059d010601f804106820d2419f893c844f065c0338cd912e615cc113869d04ee005c0a483a4844f1b5c11346d9879e1fc234ec5730d3a1b7c6f390ba8d3b15cc0cb802100ce1a8c37e8495124a1ed434e86d90e1213541ed85af04de01cc2af8179073d249659790568ae7065c03385730d3a31422b9c19712e61b3466c85731c3240241e782d70c3623fe30f8fcc8ae7065c4b987b50da6336401080670d4615cc36c84d50b5e0e7c1d2829300e605e447f81a520c923fe305850711da27ac78c8e771bf91b667589025126d15ce0cb89df05ad0e06817822d002d0da61f58a6a86730fac5344021832e019c19c802109c215647c483199d26328449d402180421f3419c855f01ba0e040cb802106d2019c8648d730f5e0c644e9438180421eb419c80210b0638e406e80e500ce41040cb8369174e0e046f3845d09b63a5c80e880708890e0622986ed1d2601cc7c9901c86d31a0422c87cf1d2900860cb8339004212542ab83691bce43021b4c68108b224ea113c6d920e9008619c855f01ca00840338197044e0da406e90c31ae6379c6898e97011642521b4c68108b21b4c3da83811d29089e19c855f01ba03940cb8067044e0c6449b88f9180223ea18cc1970672019c2af80e5200e15ca113c2270d0211646418e931989089e35190770dea114c82b8e931f2601ca010c3390abe03740728ea7032e019c35190bf0632008436b86d91bce11746b98d1309b6089c49b88ff06d223da113c61d218a1e54222402180ce065c19c83190abe42fc06e90cb1bce1bf46b98d130c3a089c49290010041089e0fc8227205d0c662af90bf01ba3a9c86390cb1bce1be40288d731a26187418c8937124a323c47d431983f2005c138822305c60e7418c8254a197157c864c0e52185431e85f80e50dea430e2298572a17f039483bc4590ae7) (ReplayFast.packedGroup 6 0x15743a4875d0ebe3b4c66183fd14d90e3e041804115922b3c1c786f8928b251438f909c871f2a7451f838f19d629fc84a8cec99d728fc56b90650cba120c3b586a319d62b042e890a71bda409403884b70a5640443a4875d0ebe1fd4661895d0292253472f5011901640426f6c5d1141227544ce83e10ff2257c4ae8963183e253448482171d86018c41b88e71bda13a43aa8ed314da42b61fe83fb198537b657c8523035e18e2675c52f20d240946f6861d19d5425e75b8936871f2b5c033860b212e12dc29584e70b762aac25985b9025642ac53f83e7075e220483d894b0e9222c43858261071d42ae74b814b126d425e3058ad720ca2a74033865d141227544ce86a3212e2b0455585d10c22184c25990a7215a3c1453f888112a222a46408c909e0b40948558f04a15b41944af895d183e253410b9058a15728244ea899d0e921d5c57c883702aa01cc3048dad165e24da853c71d2002427657b8edca12f182c6f68a7f2122176c2ec81d5212b429c4af41d5875e0f9c50489d5133a2dfc3fb875703aa229c84b5065928a2bdc83241d5921e22cc4a2883d106e223457c818f071e07541c65091a15629fa6f6ce9321222cbc75d85b1126e12ec13b8c83074605246f65091987e09bc5888eb7074624dc2d68e96a1133e2416b44b3897a12ca82ecf89136a039482e5077936a01ca812ce9320d5363e39584b70a56114c2f384e68abb182c749855d165e0b5c42190248abb3e2413790770e15045e2c085df16ba363c34e908f1d761e343c1816b032a019c08b809f0922157406b80429da33e9c7684dfd802a37f283bc5ad074541d639484b70a5617b42735005a0d63efc8025073998e1fc2836ce2b1a8d238e4718522a02340443cf82bb0e1541ae1cf839d028640f2834c72b00ce1a6a832c71f07821f8282cc6110c262be441b85d707861f8a10bc2170eae3b5a82bc4d10ce540f61378072a04b09bc6d68b1112811a6e39584b70bc2139a01dc03b00721a6a80fcb1d05ad40562f18805176140261f687f6a00f12dc2734ec1878e3b02542c581150930e6351843318720082774c2911dd100467618010a003110c38e86729fa736340da863c886b178c40284349f8f03341de83149f7b06547d2c16b013d045e5ae852f0b02177c6c7869d0f1a06540b58067013e127c08b855c9f2701c47e34f659f7a40d47624a1186ca0d9c508477d81ba158a197cf931f4901061978e770efa0104397868b01062b3c569874b1eca07ec10288e9163a12dc70c87eb00e6203c0b785b31f5b186c5554f65947e29fc569872f1eca315c1f38f9312ca42b452b4fa584122c7470c4f93853a1cbc1008cc7096e23a27b2c7f11912178c4074041865e1cbc020477d865e39dc39c80410efa1a2c1048201163a23a470c84b7198d1df61978e770e721a2c3be87eb19120a7458e4f398bb6176441a432f81062aac3db832e9e4b12f46738ebb134b16e40b88c98865f020c567832f15a61d2c4d28a7f15ae39dc3518a6d07e22c0c4af895d183e25344598c9f1e723d941038f250d153d9653f8ad715a628244ce8a5720e238a477890191dfa1344388815d04c21c24386883d097622343b482a504c53ce6041832f134a416c56b4aef8b122bba20fc207083e1a2a07bc0f7007d3c963888e569e4719fc3988e8e9e331d2c5344db38e222bfa4ecc90b1f1236ca197c7270dc61b944d28e770d46276434581e30412080447484b7097a01cc0418a3f151a29fc49b814101b202f46e580ef159e29b43dc82f5043203e4512804506a20cba4dac0e5136927664d287270dca1a8c04189d915ad3856588893693b3295c53f82ef076a0f9c4ec8dcb147e29b41a28e1493b322d44af89d89dfb0ed4177838a9cef19f401049a58d46010433f8731193239dc83689a49cef050c74990671943334c1d149a58082328438889a5159e2b4c56b8a570e960e6472ac35d15fd269635189a50f7d390e3fc87f506d21d2c19c4d7d852a0e72650c7270081242e7c485b28a0f141c597404180ce010434581970dfa1df4673890b163a38641e88073096e42e2485c29d1332242c70c477d8dca1e0c77e46fd8efa1faa0cbcba704122c72020c0670d46065c65080830dfa062467c84b70b5e33ac0208e93073d33ae7b081a71985328674b827719b212dc25d870903fe01cc3b481431ec227c237ecce7194224da020c18919f212f42d484b700821bf2650c14b062e2cbc2dc89991ec212dc25d807319420052673c4bd08621c1c2868cf899b33a5c13b81e109761c241658768998b2f043fb49b59f12158a259c46f086112662d985b1028612cc039431782962cbc5a8839f0b723e2461f817d09ae1822118c657093219520cbcc8315c21b940338cc5136a330c0a481a7034a189c4f88231032e0e7c18b868a832f069c3458949032e082a4daccc519061b9403386a3136a1a2c100823119b2069c0d2862719960c5e18b909c99b3320c570801920c526d66418ae1136a2c4438685af19b2069c1d24cd9802e00544768d7d11ed33166418ae10dca019c0418cc3029233143458209040216cc2dc8f6b1f1212dc25e8e7b0c1224dc650c1a3194133165708c8319861a2c0a489490e1a331425b82d712923314039817d0745331614e83a2998700546f64ca182f602f2641c75f1ca930fe2f0906a9877))) (q (q (ReplayFast.packedGroup 6 0x93c05d8a570772064c38f9060877326744ea8a0914fe0bbc32e83b912a22444477886b17fe2cfc29d853903d2206441c85db019a318a1dcca7f05de0ed4220865d0fc617641dc8677121a245442488a30a8a0c4a1dcca091d82267441a888510c60bbc1da84410cba27542cc883f03d223ac6b7886b116a26a40c78bc3026d02ee041824f14fe2a7456b81170de22a340208ac9159e28244ea899d0c1608e4351859906020ee4560816b010616643518117047201044ce89d514122b3c56486f1151a2b5c54e824f14fe0c041dc8ac10c1602ec08dcceb02350ee6220865d214e1744756871f0b2e274c4a8894b122223bc60f88b10771165e220865d12be257448888ef183e22cc1dccb3f0772152a08dc067187e363a05dc083049e29fc54e8ad70c16045c378806d04061e345608aab0db617442d985b101763b2c2b685970f6e046c53683a705262c643a48be28f1b09ec1808a7f022e1bc4546804115922a742208acf0cba28244ea899d0c1608e43518599028e25444a5891111de307c4588bff167e0ee42a5886b0bb60bec4c043b9941e14e40e481cb1dae1fcc27d83b9031e372a0a3c27b060229fc3788a8d153a1104504899d04721a8c6158ebb028e395c76189370e3a20f40e38dad10ea1d240f98b9d18ad093e0418a9d15ae045c3788a8d00822b245678a0913aa267430586a3049e295c5878ac11c2a05ae3c6878f0e5a05ac5cc4e159c2a0e3a587c4410cba184430990a70ba23ab47a5871f12a224444778b0e9e9719740c98ec1106a21043ab8f051232257415aced7056a1fda782c441121e2d645874e1594ae045c3788a8d00822b242208acf0cba28244ea899d0d4609ec70a8beb12a224444778bff161d397e2a9854b019a2fe270ac69b0b7617445978ac1126e36b465087830f0a052432b819916a1093e0418a9d15ae045c3788a8d00822b24567860b03aa093c3888ead071e2b02127c1170de2020c546804115922a742208ad7159e197430586a3049e2b0485385d11d5a1c7c70a895f12ba2444477894d167e154c3f181e31ec5075639681d493a718443098e2b20da20d44e987f69c4b09bc75b81f7126d363e12980731b1e429449b483f8882197476081e9106a35bc46d884905e62044233883f09e612b270ac60b0d36093c56086110c263c1425b90ab0b7137b61e49080876f1c7c1db87e09bcb379c2b1416b987e195c0b585b29b971ea429d8a0f0392072c76b87f30eae0e4c1c5883b02b637926c9c1931069363e7b48ca195c2328400b4ceb803e3f3a650c75f0921302625e8431181230525eec349149d2df603885df16ba3aec6c9901b1ef907de0fb826d0545051e2d9908f028e00547c7908495ef12f44a7494582ea195a480c4b71d2d22b625b817b00e51be618b8f4b00291a6e25e8ae11906053231ccf7100e515260a185b8892b101c25b870c880f3d6403943119b5a422c3a48f4e849f019c12782538a5a1a6a127c311049e094c74a41d587920b940ea43119d260e3c0eac26f04060a8a08bc3110e52020c2038a7f15ae0104188871115922b3c37c872d17323ccc0aa8a7f147e182c0ea905d022e387a0eacad7153a29fc72b9091129617645ab81d4880f020c56b83110e2228fc0208ac9159e1be43b5872d1732101c82e8a5715ee2f72203c0410df22b3c5648a3f15ae101c0aa87110cba28244ea899d09061a8c54e849515823b742e890a7128a25444a58955106e307c5ab890911ca085c5d08638892b3eb41c744359d263282203c14302aa1c4432e8a0913aa2674351860b12162a741c78ac10c22184c76e90a7128a254441b8c1f042e2be21c7cc3f05ad0c461c78067010628fc0208ac9159e1be483a8ceb062217a43f890730ac6295c0bc8b7d00e60f3c53f43118106010437c8acf071e33ac0339075147e2b241888a7f16fa33b452b895f12c610d466390730fda22a44848ac10b762c743c18c811b5a29b42038c111449101e1b68321063e03541488e148623010437c8083159e0e3c675806720ea120c3b58d8f14ae101c7208ac1062240140d383fb15c2330a203c083071e010437c806720ea363c52b8acf19d6120c3b5901515820c442039004862328fc1ab8ac903de2a745678a09133a29b41cc849504320bb47698cff08861d5445388ad113624241888d390a9224026c7ccc720e61fb458e878304de36b4588909699d7019c5558ceb0bd2210a675cac9153a182c80a8aab00ce12cc56086130c2228fc50489d509061a8c6758a7f1922197410c8c811da60bd445388ab0eae232c48e88450a722e4c469846a99d7407c1e7826f1d6e24dc64e8dad080e0e8c0a48e7895ef2bdc57f470b880e0c5c2ae875d0ebe330c0a48b51121515766288fd9126d101e1fe83fb198612ec3ae84070e150e3e1c7855c95df052c18b8b71074a189c13a80148c732be429181870c7115760208083147e2b2452b81ef15ae23ec1ab8dcb0ab92a164a881610acf0fb4008455d941227544ce8a6d0732311444e8160871f020c56b804100ce2b245678a3f0df20e3c5778a85144a2b042ae8a7f2066182c55585710966210c2b08f8901ba2dac13681fd1b5a07843af87b7046915766c78e93204a0f842ae87f912ca20b45428ac115de289471282d1155615c425988430ac23e2406e826f0ace24da2aecd8f204a) (ReplayFast.packedGroup 6 0x232a02fc2ef03d23c145fd88ca802300443ed81170de21dac02086a30e52019c02f8083159e2b24546865d0176051c53f811b02d6257c4ae896312ca307c4598909105a0c4452b830b153a1fc464287eb0ac60f9c69d8783100a05e40958ac100e630246a18dad126e289405b8f0c861724442208b3f061619ca188c72900ce41cc6d18793200d0c2e14589d5133a0bbc0f4886b1ade247c55587230c361464560416b828e05aa08dc5e906162a7205dc1170de2020c54680411592017c00887290d4602ec54e811b14fe0c2c0b5895d116616cc2d8812b096e41cc52b83e71a750c2e2208a09133a1f6c3b585bb163a178c13d8ac119da257c4ae896311de32d448485530a3218dc0af8d8a8237046c80f41478e52019c0a38ed100de01c480387851ff5051e58e85a90669017e0418aab0082020c5648acf0022182c394811700be3aec2d985b1096e12ec5d887831e563284661893702824214039405f8de22a3430580bb153a110450489d5133a08e435185990b762c742f1827b15821844309811b14fe017c1f3865d0fee257c4ae891111de307c45986770aa6152c76b80ad0f5214e46e581c910360c2c066886917dd017e3058b1d01762a743788a8d0bc62b04309861104f617b42dd865d088228244ea899d0e521f6c11c876b0d461d243f987571b5a20ec411807f15f221a44298923111a225416e8147116a22dc48888ef121219dc33985530a961c8c0568dd700be3b640f4824f836e033a0a3c11b14fe09ec3788a8d01762a7422089d5133a1a8c2cc814714ae0bbc1d4824f071622fc1318007075234ec20c81b5026d093e48788cb1cb219da0a3c11b14fe16646638ff504063b146ba8a6d04c209a417a8393071604ac1d68b710b7204dc66184bd014a021a08dc2e50e521a6c1e78e2481771ca403385e90b6616c43f88ebb0fd6158c25b87830c063cac1e7901a804329dc1778a4e8023020c0108a7f028e2b0435181170de22a3405d8ad7159e0104564865d18ce28244ea899d0022150c2cc811b19da257c4ae8911183e2534459824f18722ffc1db8e2b107a2084446832714ae158c3be80e51dde302425b8073173224dc1368310864f21a417790191dfa21ac05a81370a8201ec0058262849f243c4a68bff049d046e53f85bb1e6100860418aab0d4600440418acf00822b2432e802112be307c4888c39064e046c5778937085210d208dc117008200440418ad7004225744a686a3159e2b2432e895f183e244461c8327095a046c3ae875f1986069c4eb411b822e0104008808315ae00844ae894d0d462b3c564865d12be307c4888c39064e12b40a386f1073624dc0a58e511d622dc483184b701460b8c08d90491b66295a256c5bb1f121f8c39682e5074e3892010c1470106004405d81170de201043fa87f90e920f8421a814b062e2bbc5a889db1f12141c01081a51e1a16542ad443598a2157449b872d173212f47c48c4c828f045c37880830082004455585df08fa379c0a3442993e21dec0a48ca0873709dc59c8c6f0e1212ec036871121122cf431381e3171640ba193c4bd1812050c2f585b6828f177c28d40218042379c6268b98823707547c49025080e01cc1cd89b5086a0082008c0bb0082045c37886a30b32020c4ce89d514122b3c5648a8d15ae2a7432e8c670022295c08d895d0fea1fe43a4814702d733b453f414787c22a7456b8a8d028e2b047568711064d051e1f08aab15de186c0b5855c8237110432e890f129a2cfc80081931d8207a441a883911b635bc25688cb05e62064233842880232b5c54e801114fe34b454e865d14fe1a8c3788a8d0882243c4a686730e222aac08d8ac10ba23cc208dc61b028e046a008cad7002225743fa87f90e920f84812872b064f15745778aaa8023075435186f1151a19746338441121e2d644a68b3f200219cc0f1828b0022258c4848aab0ae62b042e887e30c6e154c1d380bf064e06dc1bb8a248ae7186c1c74011941227544ce87f50ff21d5c008454f83d226a21dcc3090a9d093e1db906c836714b483440bb81062b5c3058117017606cc52b824f14fe0bbc1dc8f8912163aec2d8812b096e12ec039813d0282330c49b875f05c609cc2b98ca107c21c447ee43b994fe295c0208ac9159e197408b86f1151a28244ea899d0c161a8c13d872d16fa2b043088613077225444888bff0baa175c3c645d5929622c44a8889d1582184c308827b159e28244ea899d0f1a2d8417783b507e22f8c6498efd0eae056403f8313111a09fa1dcc61114ae29fc1778a0913aa267430590710b7617542d9906d13a604ac5d4895c849f295c56b8a0913aa267430586f121121cb417280670e161a6c7128a6d074e0a741768399207e058444e88a9061e33fc55580bf042639fc84f41b38176182c08b86f1008206cc7c48ebb0b6235cc25b90768367020c08b860b0176093c53f8ad700822b24567865d0de22a3450489d5133a1a8c13d872d05ca2df4101806715822aac30886131fc2014451283b912a22554488890917fe1e340d990550bae18f43a48513008241223c6c8351a8e21043ab835c87730ee42cbc5d50e3a1f7a1dcce2b0c26184450489d5133a274c41a895f1082307c3ab8ed70426087c12a836b14d9093e0ea90888177020c56b804115922b3c32e81170de22a343518a9d0882)) (q (ReplayFast.packedGroup 6 0xdec1be8e1e864f229436d81471e3a35d470f8327009a346425185250f2e120412f801f041d35d636d8f8106420c7c0bd860909ca135c2dc901b011a349e4c2870c922b245453a4ca794960bbc7348aac922b16ec3d88d26914b16ec0a389150f5e1ec453a8aa7194e387c1bd88a49a4f0c9c2c98bd2922b1f643d887af122a29d4653caa3064e328c5e9caad07ce29844408957143620b41a68ca696bb1974220882a864f2a9c54883e7155a2a0c55286a9075e261c4fa89bd064d24565538aa3122a164c53a88a5914a2ab248aca75155a2a945e98b5d1505204e27284dd0f451f4e35b8a38828f0044409814718e217a43e9855f0b66156c0b68b0500cd207653a8a911546207450d41478022204c0a389151913200c2f18db8922b204c00881470f5e0d46374856b0f8e08c66448793198d051e008881306a2245440185e3180e1fac0a382a1190a0f5c0b781750b6a195c25d823105d5245600887af06a2004435189150de61bbc5538aa900bf2a9432e874b15222a8c5258d2715061c5c38a844114ea261c4fa89bd18ae257c4ae891100bd349e548865d1506245c55144019006178c200482b9056152a604c65d1a4d24562b58351902600443518c09122a1bcc1a88aa71a8708e450749159a862452507cd7506022a9453a81c98e96197462b895f1222307c01d8a910d322d4c541891108822cfc53086730516072417a8a0f10d535d65f78aa89ae7200c28c4d4792be244459e4d438022204c5f7835115521ec45198aa51eb629825f7c8011fea2c747d848f99dee29a2409c91506a223e4409801117de1ba48264d2d83d20a9a675c12b1f2d2b563a58ad499a71d2c5634095812a09a40498ec8996b023c8434ca184123662626c5df1873160c2ad481380222fbc47c87af00221ec437486e700a639dc3e787cd1e4a3e4c791868b040223a425d84b7102601cc0468089095a03640a08ea91857041c05e4c1d8e963cfa409c76910252fbe1a88bee98131ec40084bfb896e17842d8451b802a146a5f7c8f9178710a455248f991f2245656c801091f323e46cb801091f3004448a88f90f5e1bbc37086ed14ea014c70f87b1025222965518a3314c2286c71688a5190104a6071837b0b1604a2198cc230661245600887af122a1b845524ba99466292c1ab82ef1839245600887af14ea004437786ed0f5e1ec43518a830cba28cc4fa89bd152229842208915190240ec23388a70e3a243c4a684ed167e3b0c0f34b9d8882090a5aec3af07ce261c4fa89bd064e2a421a8c7af0021090e02283f106a2090a492c9510fc123e62ef8b5d0b06249447c855e8f271d0c3c94b7d916a0e325b5c2f5075e395c1f18fda96ab2b3459cca6b190228f245cc20711712cd61b38a12964f38642d98b19853a05bc03942a7882a105c153818316a92c562669056961f14342848431011526d664c86ff0bca26d2577c73313a730fc7b585b0936b04f42da49a59d761b6c25e8ebb134a33aa4a2c4bb129d22de64c88b6926f2c6414983dc923f12dc593455d8aba2b3a48acc81166a3db247cc1952035155653985551a12297a45bcf6110271c244c2868a8e832c743a08dd88def2e6457043278cba17443f18951122240044a588b111de110459f8ead0a96154c38f87a90a720e341c5815903960c9a2aecc8114d9151e1d7894d1166395c1c587111b9d146e00b801911f1089e25e8226886b01b44da442581f200fa050c88114ed010677785628023028402080110dee1bd421a8ac9084a146c5288ac5158e2c545644425958e2b142128b1514a110962ae8573143e0d9c57941ed86b2243c5ac889b196a2cf44098b2103da1ea468b40a181062b3c00880a1086a010437b82390a8e109452b8ad3101e22dc3f3cb050bde1e3657887ee884b151c008808315a62b3c050843500821bdc11c880f0f1a0e9c3f384248a8f020c567801115a6028421a80410dee08e42a387371556295c30d901f116f29fc1d484248a8f10d42f18083159e004456980a100821bdc11c86f500ce151c3f883a71f4e109243ccbaf144520fe26985330a061c1a3f9c26f1d6d0b0e2f68fa70fd9077e16181df046d10963a5865d14ae27544ce8a7f07ce0bbc62b895f12ba227460f886b11662e444a18425209e0e2c05a81cf055e207c43c888d044209fc62247e79f4e1e4e2f687ea8f1b1fb421a477d84ea0e8a385c29d053209522eac0e11c7111f61ad8a5285bf1cdc04982df1efe1c3428487688143020c2ea8acf00222b4c3a5865d086a010437a86f70d46146440785e30aba01bc050907314fe1c4462b895f122230e433a847d03c61c2a2eac04100221bd437b84350a32175440747238286334c203470b87aa1a8c762902c8143178c037907300da401420382d7058a09dc30e861f014117562b9855d8bc62c14033855d0fe115ce2c7837701be06f466a455d8bc6368c66387e70a8f14a480345418fe2410c06f8b048a37203c28ccf731b4511f62bb861b0bc616cc23e84b3096e331c8398737160a180c0a0832503f22daa283cad51cda2a02256c17302ea0c8221ac0410d46004484644299552026455643b7815a03421cdc5891d4d0c9e41a8d6f1fd22042188c72b12010c2e10681dd092905ae13783a280bf017c33b41478f1e251459d411b84ce0e7208bc5e9176102ee487889b0a8e) (q (ReplayFast.packedGroup 6 0x1d3c10d869885531d3c15486988e9b1d3457c481d979e15ae5298ae714a9134e1f687570ff9100616e841885bf2b5c5e78a5883931c9c5704147979e2922080c0a91351008601084010f5e2a9c080802105be051c19e84d30f622aa453a874b0602315c4af8c1f03921abc5078aa50cba30bc53041c98e9629745438ed31e3e0722269c05f15510cf6397868510aa1a1a16fc1010042051c16f851903ee134c1bd842f163a1fa43f28321063e035414881fd16221c24044833c89a7051c01082df03ee040455487b114ea0926553874b18ae257c4b08965183e24c44168a91130e27d44de8aa314c22f6c552824905ea327c67a865d07560eb45fc886a85bf0084080814705be02542b542df822a29d20fbc72f065e1a1a04ac0950e5e1a143438455040a2c74593409586fa164c3d8804d194610bc2f685ef163a1fa43f282df03ee20fc04a84a707b61c3224dc3e718ae364469d442f8b2616c4269842e84932a8c5308a1b069a279a02fcaa717b6017a08ac3e710390406010814701db20044fd87b10e5220043f68bb1163a0a4c58885e316ea1ebc14c8cdf09021e6c3af829d197203b46518593046a1f64251811502321c340f085ad017a00f2076c80117621ca43f68b1d05262c4465c8bef1e06178c5ba87af0532337c240829d074e17bc0768a7507ce1c342d68e1f0f361d243d18b1109360d043e884a30492078401e8f8f017a2a44505810089371f6424d825e96eb17b42f78b1d16761fb414c8b338f46337c0514a0b8fee257c44e830f0196286a40ec81d149527ee3c98739178900863d78020806322040188e1093d727ac35b86af147927ae54586b1145d24d61038ec4922b080474845798b263d1a010c0211559151e49a8a0a814316444fd40218f62028401085791666051c2a38a7b14fa296c3a583eb0fee257c4548c1f122a28b43588219069631546174547828e02840108579166624541f389eb14d22b3451d82f51dee22fc45e854716ae317a4f5c9eb16730bd453049eb87ce27ac3a4874b0a8e229c59c49eb875e27aa599c147128e2632585c3e7075e23044a8895f082a395c3fb82d10e222dd24e2c59106f61f622bcc7b1138a00840508a75075e051c2bc8987155227d44de8a6114961d2c1f183431e7e0584388889d0d0e078c6224579875e3c0c4ca89cd14022a645298a690a0a1f141d88343144215e40b0859106fa03bc44e8c45061e078c05f8687024606f464c49eb98ae41ec4ae85bb13d529c632b8fa50b69271601089c50141282e39386850d0e414c50549c5828e251c4e24a139e062a4453a898713ea26f45308a4b075e0f8c58c834302c2286c454859120a227ee1be87d88a0b0f9c28249c58e4e24d45fd86850d0e116c4a48b10934b0d0c1a68a12928f201c2c6852f0fb219643288abf037a30fc2becb1f17460a5c3d14021955a2a9c53a8147128e00843d880a10afa29c448ac3791d1915f6050894700421ec4548857d14360dec48a4021928e00840508147131b1c9c342868720a6082410088e8928f1ec44a38a7515222a8c2e88e4712962d5c5548d8514c1251e01080a1028e29d470f89358e4e1a143439053040a07ec4744883910624d248ac147155229841d789471d1a28ca42ad0530c13420c693402194ea051c0508021152224541bd87b11d1a1824095885514ca28dc1d78c931616320242ac5d110a92456010898d06de2454304c6090b6526365488a1b154615f62e8888112ae20b47908a60804329d470f8021101a328c54887b114363c0c653857c804302840a38e1f0042164c1be804d19461c9c4d28ae10d0e120410284a50f121e5c3848dd51ea500865488a1b194e00842bec3af131a27144fd8bc3149d02863d780a115590cee403858d0fb20cec55f40a18f5e02822bcc2f506862cca050caa501422a9a282c3af05de2c62050c0a1085110be1ed849d085e141424040a18f5e1ec453a8aa701422a92121c8a902c1028605085791a62051c32e857d075e090c1bd837d06762ea4541424394c20bd41f183af137a27d44c38807028e286c55f8a8308821aa458c824314960de4519433b900e14bc5e88651023a3464252842b06752afe403852f0cb219440bb8c3f013e023c76d89af8e5a1e8a2bec0a10af234c4403862f0b22286c4c389f5137a15f453083af0d520bd41f18abf16320de452545798142051c4d788070fb215e453a4abf8afa29845ce8a32935f1ec40508147100e1f642bc8a91100e1f642c88579135e24542d985bb0c96286c530834d110241ec4ab8749105a1e841688d02935f201c3ec85910af21eec7818a4b075e2afc1a18a1512f227a44d78bc387ce2c6255fc3af16d2286c065830f113a27d44de83e702c102166998085071929c65388abe8c1316e436d84d71f023dc43044ad985ea337464040a195b21ebc0508bc297a721ac0b04b3382c222a45fe4b1986b2032c54acd9f02c127ae4598dc881431ebc0504915864e0c841919035163102865568b4f01421ec42d9812b14ea215653083af110221546494327817205b407440a18db63e042dd859915b20c9c56189c513f62a5453b89eb01420ebc1f3907b09f625444a5875711de22c448a802105ea29941b788a4922b0e340c78618864f1ebc19348a58f522ccc19043278b760c9c3d88bd314e90c9e48a8a75064e) (ReplayFast.packedGroup 6 0x147c48b87110e2a1c5c04a891117da011a04ac907125e1ddc16a80950c26184457c8fd3168102564af892f120e044431d40478882147c352865d122223bc44e88d7167e122424681e908ce397c2dd85d31b1a1fc441a8833074e20445028046805f004c5548aa70e962a44324802f14663b4c6ab406b896e24040f6402f95462a0c0cd895f0c6218443058239125e241c4608aa9154e1d2c4de89f5012a06d42e983bd0c7a144c2178a1b06b201ac017442f8de601342c98c55085d025655186110c262aa455386a50e9633d44de89f5130e2d043bb87730c661c5c28b809507da286c1ac841a8c632aa4553874b1eea355a0f6ceb11281066e5548aa70e961a944de89f5130e244443f889d183e2ff40cd8a3306ae07bc16d8e3b1c1e3804122843b1f8e20dc41a8833102201241798c3083372a9c5548c1f1722084c54182390de607b4026837d0336096c12e842f052e2c720f6caa3137a27d44c387c5143506460d7863a82231ff42068776805f0d6435287710ee618c416a802e812b1bcc0cd809480971f9c161402f836e032c0f6863710be00bc088819100951f164778861113a2282161c2c30fd51d065298a511e862962324c0130161053625e814c81632a942148aa680271eec02f801310021d046e3401394962ab44c389f5137a2d3c5488aa715462a945f5865d12a2252c47788a916ae004c6ab82ed07d60d0c31f8cbd065a1fdc5bf80b1056d19163a48c508c7f0bb41f5834317a5152625d85490ded0d4625e8277010d08c683e8a6e804329d4010861d0c16292c1a882310c8a2b441f38f311e661fe42dd871112ca20b431f8acd044e33e425b8da9040e28ec3d888f88463200c11846458f6200843058ced12be22a45568a611e6632043888a330dd224b231fc0210c3a1b844c68579900e163429787d91cc63a8a1ecc3790dd23a321a8caa7149635cc010861d0c3e182c5568aa51f9a3ccc67684290e22257c40388a90ebe151c3d88a3319022982174c2f51a5509263758e8c80bf017c5554115840e2454042c25f04b60af411b405f954e29d43d8805f022a0084305808514962aa45308e4312be22a46408a3305d22f6c124819b1a850ba61bc802113b60d441038915046e095c174831e810b0214010437396b225344658c1311490456010808517de292a042c60b1a762ab202fcaab005b2fec305805f0c3e187401687a7010a29ec42c865d0cc6199453c8c89150229cc4f6897d13660c0408a8a7d0e961fd44af895d113a25341df8aff1d862fac61e84d1194d04562bc8114810b1e9c30e860b060202142f18803180e1fac1d382a1190a0f5c0ba8bb106e62a6467683b112be22744d88a210b22328c7ea437390061e9c32e837316ce200c5c4872f19a61fec4af83b1113a328c69343738e5e2a5a042c7a70c3a187c317860b0b3202141b9899514023c3c56882a50f8a3cc479987f90bb2176c4ae894d116634cc77e883d111a075a1b9c60b0c3a0c0432e8373022a0ec455286e9155a33b44ae894d1cae1c44342905319f1045608a8aa486e71664305862f010a0c041ec87a70c3a187c2c689ab19da0ec44af895d0de622744a688b306e6192431f8645137e284c1d489b1144e1ec41be8f5094270ed472b87110d0a1a1c22a8bbd0896078c10281fb094a0c4c039803d017e05040bf49bf8cca198c32e87a706022b2c72789fd1392264456389bf076a3b0469985d9194d0dce379858d06021f641b98a13155926ae2c68301100e1bb43ec89ab04971c9c2c688070dda1f642978bcd0f461a1c00b82970496082a4d5c3410cba1e9c56589fd139226442828b0b135622a401cc0391ca515e63938bcc805b2a9c53a8bfb00be18743058d751006178c3f587ef05420e9c1808c8507ae05d40bc802d152215e45b3c2eb0cb616441778aa914361d2c4d88b670ff515e654882ef15521d2c3fd83b112be15e444e89b114350dfe3ec87b106fd00b6401802c971316345c44d7597f6017c30582ef0c5e166404289f5130e26f45568f3107ce0ea42ec85db19da257c4ae889d10d62534459853b0a721514699838b062620e40e58818979b201c376852f1799349e4d88a1e8a8f0b8c693408585de27cc4c18a9f07523cc41f38f3319da13444ae894d1166021208ac6e10a8d017e02f8a7481db38bc4bf405f97f603b46ba8301155a387c08a819b1552017c1a8833c8337164c02686f31a0a18ac0d2819b186d045618081149b1f0d0c1ac8a1481db29d45fd8d750602387c37780ed155927ee40086e113f5362e26f85329aeb29d43058d3b8fb62d3c7984d278dde1e6a66bc5e5193132e62c7852f19ad329e41a8839102221cc062830f06260d5c0fa4c55894a3cbc2534bfd8e2e07c459e4bfb80422aaa58cc3bf16312fe67148e8482a7006c0a9443f900610fa5f0c3771fc92f4629b8e1697873fcc5f04ba9900a3fd45ef8fb091430d64450472389f6365237cc72300e50a1e0a586f8807300e41434b9d80da0e3a0a9cf9502a510fe2c1843e891700642454b758e063cda593c0711f0d27de13b89f680471adc01140058602001210dc665043526d630f89b4842f1aac10b431980e20c62570c2ef1df517562c285d492670bbc4994a498a5e3cb2507c5e90ab511ee285847a9417156474c4997885a265a42ac2a11c9520fe0d786368437)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c1cb469b8236014c01680131c820b0c40385910f621f9c34d83e1080a05240dd81a30b6604842dd85e5187e03ac3f98b99074e0a643cd87491dbd1a6e34d87c585ce0a3c14c839c8d37088c3a484df04ba149c66f86510a8f30fc42a8d7c84bb37f428d8f671e1d088e658879b123e050c5cc411b805a004c40386ef01420144111861d0c3e3f34171811b06f21f6412e864105961e8208dc02d0026390440387b10dde0284111861d0c3e3f34028811b07c21f1208dce41100e046a107c29f041d046e17186ef114a151c658811b1cd5088e009802d100e1bbc05080510f62390434d808d05c624bc1bc825d04be3fdc1118203062e022461f8498925f00b434d82e3011a004c40386ef014201443d8892f1cf23fdc2a38259053e0e3a497c02d0d36004c40386ef0142014472082e30dde22942a38cb1123e046e0a18073072a046a48fce7b0b6522960468091058e3abc1d2839d04b2050c367469b802600b440386ef01421ec4720869b06f21f644528405062e2e1c10181f9187e12644a048a5829216cc61f864b05ca26ba34dc013005a201c37780a10f62390434d84051f9a149c1cb85e5187e0b9466f8295072a0e7234dc013005a1a6c1f088070dde02843d88e410f8b29845568a91130e27d44de8a4b0f8a286a34dce4109bd122e15f87a0858700b400982c30c3e18747e684018e4e320a1cbc6571f7a16ca161c013005a0b0c1cb4271965e09c4133849901110e5e40380470e4e414c34d853508b614b4328859114e10b0e0098e41008e053426f90530a6a4082016c0130f760b0c010c02d00410b0e00982c30c3e187430588a50b7616ac2f18c3f123e122c5568401072e0e9c3be440188022d4248fc013114a30fc16185e50b52245e1378c990e19229645288f980262316058804b9006012a452c7b1002600bc161861f0c16145c18d90530b5e22942028f610efa1c441d38e4312ba25343f08aac805f200c01787ee91430bb477c45b59442288c04c8a1e83b33aec59790b703b216d2161c013058622843d888f9118a178461f826f122e39e4202899910c22dd44db4917a0d639ec42a85ad0e19231659785b1211e0b5c462801713ee3a2c14e8cd891f31ec445080130586004c47c84051ec21ccc1c748f98a2e004c18b906b204a23e44a089f1028632643678da891f312f475d8c3f10aa0cd2462d01d097a3aec2f08463136e256c587847e830f061c20b48a593e240945a883a50e062c6a450c013029216cc2f08c3f1cf621864cc826f10aa0e8a42dc689053e1a12118c23114d1137e0a68149062e27c4043414d811a023c0a642c39006178c60382c307a23e9c26f8b370cae194485e8591013d21664c889c913fa2c4a114c2e3045209723feca811482320453742c18f461e6416082e68fcf2a7c5658a8f088240323e2c2ed16311e4e25284a309b614ca364cb5514f919265338c81147118c64f58acd14761b24544462986860d2c514442986862fda009c7af002510061fd83fd09150e5e6278e42872b0a841ef433387d6083218dc82f03b216da106cc250fed07660a18c9881eb081c807401395462a9c54889bd13ea261c00987bb00be08345a78aad01ea2a94214865d06221ec453081d914661aac8328ed30696086485387550eae0c6c4af895d115225347298ec30f52099441c431b87d632f45dd8af920b220dc4ab81b5078623120ecca6107d62a9c552865d15222a8c4de89f5130e0e1c11c837903aa076476e8c1912a2252c309861111522d5c3fb8757108a216c13283eb0f5214ec7c683331ca60d34079426591de21ac2a582f905ee39c20ecc0990cba1c7438f831b12be2574477894d09da1f8c76183a7107220d436e831f110a02fc0f181d90aa221ac21d8d6283b3216c45483eb0f5214e440c821d0666394c0ec834d04ca01ec079431b87d61fdc5bf8cbd17761d5c82c8af900fe255c41b8895105a06d41e1840081eb1eec02f8013041a1ec41ec8a6114660d2c1f586290dc207240238727062218f431886871f9a05241cb8941072a03d418d8648872f113c1cb90248c532a9c10c8aa920561d2c358830b92be22a460f8629065508365f78197041a065c5f7830a8dfb0be440c431184ee18f47fc875d002e05241d183111d250e560a5808f01ea192418e8eb719960e52324c14b017a33cc14340f581aa03d405e463d8ebe09d47fc4639879a18f43f98fbf0112021c75f430b84ee006c1e68e9d1f660e8c0a18b0506a626641854519923e01ca1cac14b05ae0c5c2dc8395096e18e2106c3cd0a3208343e5831e841b1924106829f13323efa324c2030c7b2c745d387350df118ee39d8c968c6708047ce463180da082458f45d386f6122228bc731096e420c67c882f199212bc2dc814b216d12267498e950642082406f8072885f1cc420341978e5e065c035c68b00ce1a1a009ca4b154e004c0358b4f155a2fac1df8951113a10bc3a58aa90dc21c9c34381e30f623114530442f955a2d3c5f5894b16ae1fdc1f58d5680d7004c3dd805f13f61cbc03586fd0fd22c741378335133216b41d0406b8e5e3864113806b1f4d07b63578c7a83370fa416a841a82231ec450a409582860e92023c6e1010100e61768343007218fa017c7931f4d004e5258aa51522004c324898713ea26f45538aa315521974352874b005e) (ReplayFast.packedGroup 6 0x35324f5c2ef1361276e38c8e60928b1b8c0514353a0ce0d4a480cd51019d09e625d89450e1e240400d827893af38a479c8bf88d8b076c11b46c1826e0e420f2c6c50d8e28ba04ec09d15a61b04563409d813a079451f49d38c8e2b4c327cac70d7e2a2a323c64f0c8e2a324e5ca8d08822b224dfc3af1b8926ee16e8e228c9f1ae43274115809a04524dbcaeb14dd26ce7468a3c93571fcc600899b8f820d3c533499998022a621d5cb1f040a01ca1c4c3ab082a09f41c4498d95d6296a39fc73f15121afc56240eb85a203aa3c7c78f15121b14566497d809a266a4a3c7c108fa251c6008a50928f30045d78a1e928316244dd43718dae0042114c371009a08a2497c64914f11b063608a3c923f21547c24901811e12ec793449d8902127247fd03f15ba295a47cc6eb1f71216e368885a918b080434544cd899a131c31a48bb88e210c2452c2672111218656e87c08fe72bac53446d98bd21cdc36c47e78f520e323e9cbcf14a51e3e35686b315151d9e172820304bd096602882588e8f07fc343473f8d4e1acc54346cf96da01cc3f8829d0d0d1aee1bb8e8c8d373eec3e0464f8d8a2a1a323c6bb1591191633e80668c8341e453b463d81ba15e22dac6bf0d8228ba2d5c1b5082d15e649d83c905220e8a2a3c48b1d51145e5de8792893302fc6d7448b838205cc0bb855e88c70de46f6445fa12629ea1cbcc6b141d0e563b3870e84d709ac528433b915210a218dcc4f0fe90b3e2708462858b3ba41d142bf87d629ba135ca970462349a133c26f0e5a1c22129c26b0745092e3be8286846329441768a6684231eb401641b388aa3e9a0cec6f306fa3c52025c8070dde0282016c7af0043004c3dd802d004100be2da8a26805b004c016858d005e201c37687d9009615e44e2861d157d012e009802d005e1bb440387b10a5e0674025833b0c3e39e4245840480971bb44a3861f00950676009802d0b1a00bc37688070fb23904297821100960cec30e8ea3033a0dfc08e8b890bc216ac73d419d8dda09447e6875f0f41012e0e4824a805f00bc3d8819d0026012c0d9826704623a4c3a3806d0fe6094a118c5e1096e42f473c8405058a1c3a0d9c51704ce1ccc61f840704ea1c0c85e8404833b1ec40ce802f00260afc0d983a7079a3a4c1e485e120be12dc75882cf0e2208c41f582710fc2182c4a5849916ae407432287f6859f12dc7588901044e407215fc2bf005d0b0e3588c0c857f145c812419d805e004c016858d0de61ec41bc87d907b2200c0ce826705860b3415f82c9058a095c3878203096e1d1a161c4050c3e05244eb886113a5099e7b08999080a30fc30f82d6833b00bc01687b1002616341ec86f306f21f6440182670462409410880710bc212dc16b908f19f216dc305819d0e220c9c19083a704e30fac17042678de616341bc87d910062ab2017c013005e231212ecad114de29645208ad50c520bb404ac219041900be009809507c200bc556825d1ec21c443998c99187e050c2d9860b062e1df212ec013012a1ec4202861f15de187c4cc8c3f13ad088e35888ba83b30bb46944095812a23e20cec58d0de60134050837d1d46193c7544095802600b4373802f033a07640468094833b004c01681d904ea06741118ba50111088e25e844b19ce335c18d419d833a31420ecc013005e08440ec8fcc812b024413a8271059602545d28222812b025464e42239ada112c0444095812a40ba017c5e3005d076630e84bb03b2179448b8c3e812b252404a86ce8423187c26f402d80261eec016802082372f5408d8a8681d70984167402d805a03ac31e822283670e7c1ce814302963ba41a9411b8fa62b12075c223005a1d7c111811b005a004c72082c304ba182c13383e107f60afc16482c50fce03ac3fc895d129a1c24048847f0e221f841d38eb70366118c10840eb802639043f3860b00a6201c3d0879b0c8e1904388837f01d63adc18bc3a705c31fe45df87e081d7272c0908ca901d605e43be427184ea2f5a133c223005a09d4384809517310976111802d0026201c12e8267058a09c43c7870884e3151c39f426784ba088c048847f005a004c72082c3062e099c81b845e84cf201c1cb8c3f04ce0b843cf885507390976111811b00a600b4009880704ba0afc2a3879a84230234048895b0e5a0224108902e84bb004c12e852d0f6202347208807062e042413885e50c9a192c075812106fd09c613885b3028601cc170879b059e0e54652823288bf31444ad808884bb201c3d082e1187e0e5a129c29f181d088e009802d04a6088c403825d08be1e143d8840503321f3432c445f84ba004c016825304461ec4202814903321a6c724845f187e0a6414783a28d3700b4009825304461ec412e84050f1e275c7ab8c3e88bf1a6c009425d802600b472082c30236094c22f874909be1ec43ae825c88bf00b408d845f0f8a004c45285271f99229600982530d37201c2a3879e872f0e5c2c886508a8f2e745cc445f805a004c72084df04a7187447f4223858600b400982230f62151c202814d0622117c7af808704a630fc74987f28a8f004c01688070446046c72087c50a8e137c3ae8fcc8a8f32c4812422382360b0c01680131c82201c34d837f0f62088c20281490b6616e461f864b053626bc38282990745088e3e282230e92137c12e852719be)) (q (ReplayFast.packedGroup 6 0xbb41a1833b11163a0c6ef8184979730b45544b2f84223832239c5eb005910f62c18b270abe37a4200c0db010d0d4675d8b2f010d0b4e4778aa308e62a42061c5371d0e152c21e80c901860b4a143c277074507260e487270802099c3838709002a3fec1a88b2f203e05ec1434bc58eae0fcc3fb4b7b8cc635ea47cc45711f12ce683f8ad6964f3dec7e54b0f993229c6343868504121164039464f81ca17d42af464797be368a044c6d31d19021e043808881171ef4323864e8113022c044801492f704f42db492f81ca158a476ca9d0b8e2ada3b0c7630ec2005244fcb3914e91fbe2c08dea8faf163c02688ec8fab38f422247cf81c61b762c28e308c7b3e241cd404388de010a0b1c1e9000e25ec18681631a7d18e637586ba80833e2402042b98fea0ae43fc45f98dd62e6a299cb0f16da17e41e887ee8a2f2f2c5ce8e9b1f31128e4e2904101c6227c7bd446d8e5e1fac34284e1178910fe3f785f919290dbe71a8a34853f200c55c85f3087e38c482087ef0fd603847224295915221ac32e892e81eb0a5434780f501ca0dbc0388d590a6611b418f9081053e013c3f687c71d4511b634780f501ca0dbc03885331cc61f3c75142958d1e03d4072836f01ba0a5473281fd063e1cdc3e587ec86df2f9c03987f10633138c2ad42958d1e03d40728d59089211b42ad8be7052a0c7c840829f009e1fb43e384a2852b112473184a30faa325207acd5901d20c8419280650abe15847318be70bfa112459381fd0faa399428b808f02a230aa074c3cd052a200c40080e9003600745ec868f01ea0c6431c80dd0f5e0c8436e836f1cc61f543eb80710ac218f422e81450a2e1cd604884048c7303d418c83e1052a18e44018a710f5e2dea07acbd90d1e03a400e82951002200c53883cd01ea1cd402787af17d21df41cf8e190e5e1ec43e387c9080a1a1404785170a692fa614a83cd01d202e475e4bd98f5e34925bdcaa11546342c54885bd16ea2dec481473581d20a541e680dd18860c8410487d717ce157a31cc0e9003a006c31c431981d2006c1e68b7901720c6436e40e9852a200440183cd01d22e9c388873517b22fa418f87b10422078c3d687af154e2a8c5548aa114c22a943528d471d992fa63e5829497b303a477f49398d06159239ac29501d22e9c1e687cb0e69230e78f869886a7156c2af84e30c0503a614a8a71079a1f945e8893901d207761378be681d30d4c0ee829101d205ec75e40e981d201cc19086dd09c21f543424295879a1fbc461829517a317a410848c3879a1fbc5cb801b192a01b44614295879a1fb43f784e5172e24e414a8be700e60d4c0bd81dd0db929c61e6837b1a8a0c7c190821101be0354538829100e62f443f684e50fdd2f461e6837b0642037c6a2821101aa29c418f81dd05221ec45e8808d160a3994039808f100212d462e870697a3053c3be8ffe94e30f347d58e9c8e6b1cd45384bab80ca039458248c796ae231c5ec4b97879a2d22266c4cd0a952c663978d3495732ae458748ed8a5e1bc4252401591da00546614ab995e22ae2585c2190fee08344c7c95f0f4e3b3a491c6e90e5e2c6419e48f78c162e5a476c7af1f99146e3708baa8033163400c425b900a17cc5d8403d87d60d0c1768a9480331bb45f440158032005c00a803d190e1f043de83410d46248c1b2835b1e1e23dc47686a704b6081c28d49238032005c00a8aeb2131233e2c08e368f2f01b41378f7e8d8b1ccc7ab45478b160134651837d0a8e023c0468ea30f2e3d4c362825e821305f430340f98b0a37a2021c57f009a0ddc07d80f90212010a390c0e51b41133e4af87fe888f0bd45198c29154d10b6751808f1a0a194432c8177013d0c1e42a817d0d161384216898f00e500264a68b590a6e3a243ef854b051a058c26788351042018c42988cf12461c8400480cf060e2c2c4654009801202ac223472196b214dc2a584cf08821c82279c00901522f4440b84f309552fbe6b489628c8b1914626492589c21812466c8cd12492fb62c18e3897b729846198b7497af2a8c55685c115411b7e36f8a6e970f2d5c7664ac38b822e1c170427194ca09c45614bd58c1a281e5038ecc97a723242d0875b1a5d0b160b882c497973a7c5374bbf87460e740cf8e78974b3fb45484b9d87ce41125c3c3eb14c52dd650d8c1115452d9e09c904a966f0bb459b4b55877e34725a7cb511e360e7a0e0c175032a070219dcbbb07d60cec4af4b37875236c45f94b1fa10201ca58ecd5f13c52c6e3f687ef0e6e2f9a38ac7151da92ae63f7873717bd1af610480728cc307bc35e871311990a0e233846915f508ee59e87730cc20a0c11d8980953f32cc55c8ac30b7a2a7a58cc803161f1fb43f583cf17bd2c2e32f8720952b0efc54a4aef9a8a3a9c570c8550edd2b760d2862a95ab11c422584a0958f01cc5b68c9688e73fb4563854c8213007c0fc89151796005c08484731e2d2b1e65985bd1571042601f8109157f07e4112825a951f1b443424a878a06143c32c4a8188ae269a53ec6e714ef161c7b74a7390061fb43f585f7198d043e0f78913021e03140668e4c94e30c8474a80e5053e01ca509c3bf07d62fac0b08e7512ad281653f8ae114ad27ee64c868b0412080447484d700e527de4e58a9c93db0d3451249c38e5a270c3cd418384121a1a0abc18302ae) (ReplayFast.packedGroup 6 0x218452b8a7f14da0fc41da82e0828f32640c481470f5a00b40728bec83131ccc398860317da08420a3c733187e32642d9860b0c361ec43d6802d0baa2fb405f80db0e5e1c440a38f3514b1051e63a86d516aa2ab206dc7331932050c0c4814704223e2421785d517da10f406d8cfb050d051e12581470c3e187464c81430e6630fc00a85b709020624397860b062e0b7e52c8ad7207e1f020a3c24b0c163264398871105be10bc0a38ac1153a3b744a58b5706aa182c0a187f907c20cdc835817d1a010d561cc87f8828f10bc16f872f0312092c64c814706aa182c38887c10df21fe44ae894d0fbe3b745ee86de8df3182c0a18711066e3404257c7f90b762f0224acd010efa00521aacc9902860f841aa87270312092c30582df085e051c38887e1129625545ab8909179e295452785d10f7a1fd43b68634862f1c4438183a507460f8418b442f849632640a18733085d0b7e0c4872f05bd10be7c485b71a021c0c1d283a31ffa069c4e885690c550cde0a18481002a332c1fe817d074a1c0c4bd424b9932050c125828702fa16ca125cc9902862d7c399872f06a212bc043885502f6092a0c4cc9902861ccc19b87030b721ccc64c81430e623a4c3be8ccb0312005219bc42f092906260c4873119323a4c81286f902f60c8419b8270895f0d4425d85b902e2052c03984af010d28b607085eb0abd14460718510868b0bb432e83450d563602121c24319fd25ce1a582ed12e5285658d83cf15e22f9c3f54a1387aa0c824d2c58b0bd201940708f9092e707bc45748f5973e0c32457c161077e334242fc0e31bfd20061bc858b01c63a9c821897306451b564d28a1506b2290a330c179053a0c741eb42c9859208d2199c74b0665192e3478a291bb60fac585450785da10261ab8a1286530d5c58083bf0cc22542181c3b114f50b3e2838ad0857b374c2e48b2310bd061609d83a481db1ec4076410f9c3e28b2076c0ed10022c340878d30822f0f8c194410f830a1bb408787af1505043e08b8e09021e0af407487af17522a8c2de8c7911d62d5c6028a74857b03a408b81850daa1bbc53987b1158a29e45588a670c9222a44af8ecd17522aea087c7b101db1ebc5398aa5021e0af40c286d50dde29d45258a61146603b4553410f952206143768a8314e62a9440082cf1b8e16ec0c28e41022e2e9437784411fde23c447a8b2d114626f453089f5021e292c2048a32821f06145da8441022e1b5437786a31002294c51d82ed1b3634e43148711021e130452242cf94e6061437786d5022e2e945528a75149628cc6048aa6822f061436a8801022e00b215ec80106062d6a12ccb9d14ea2a8c50d8a4b14c22c745dd41858e52061207fc0bd010d00fe07f803e830b29cc40087eb0fda05f43d687af030a1384039829305321e8c66f8259022e265c386425989c20b3c010852f0c01061640087eb0fda096403885f70bf613743cc81850f621ebc3d68aa701d220043f585ed0bee342c5ce87490ffe257c2fd8ba514e6227c6e08aa4830b05f40c283d684b31ebc3d887ad10021fac3f6817d074e29cc0398cc71f4e0a4c14e82991e061e8c66f8b2f0be6178c325852f174a1f641a082bd04b22a94553865d0f5622bc84d42959e06227414a845e84b3012c12c42bd857a08dc00f8c5a965f20043cd87490f623c0c5ce87af16662cbc3008d0b0b0e1f642b08341017e1ffc4af889d061e292a597c7ad1002045c0094a738dc2200423642bd85960af43cd463b8dc618ea150c8030541191e5f78cec854329cc32382a1087d028640180a0912f308461740df81be381a38bc8970b451b0e37387350d860f5438b4ac3834e18aa223c9c7088d29163f58d610fd927ee173879c91bb037c3c9c36d0641003e5cb872f1b462d24007817d13f51dee3a48f7e8e8b036404347358e8a060a247c48f20051af635e831e8e2f0dec7e047019f4e3862361c6e7158d17164cb85090e1110e63ae875f00290d767b58d1284e3023c39a419f902a10e441b41998eb61ca45cc87270dfe1d7c3ae801504e20664380819e86530bd466e8d08833f067c1d183fe83330f8438887490ef61e04194835d07fa1d2438883e103321fdc522895d129a2bfa1aec7490e220f8479e87f6833306640d3819f0e921c441f08cc50b7605fc81086c301ca32ca194cacb15a21ec432e8ad70fee1a9c4af8911183e2cf434c8d150f7e078c1098a410682095a138c199034e1d2438883e1074e215481086c304e21ec41ae87e115ae2b2c6008ad084e30e9c13883a707c20ffc1e5832906ba1f82194c32915ad09c61f087af1a1609c46cb8ac31dbd164e38485090e191366384870f09b212fa0ecc1d9177512061fd8e6a860b03840be855e86073e9c40085fb1b8d070e0478091080500762c9804d0de6405c61b801d0386023c24087928077197421d84430056307c29b8b910e96250c435803b0fea07444ae88c9102e168405984f111b90aa60e886a50cba17142e4823b107236f443b867713020c14154423b8d4a2ff438b823a855307444c082ed06060aa411045ff95423b342ff8a8291bf0e8c1ce819f080917fe5c68bca898713ac46f41858f5e2a8c69882110b7617fc0748b2f0f5e2e943d8838714c22a84766895f12ba258c4b288ef113a2324484882d102e168469e8da70c6a18dc2618a4b07d6))) (q (q (ReplayFast.packedGroup 6 0x29a419c89728e9f1d6c384474d8e8a03fa24ac49502922cc2080c32304122744190400781a2001c080468f97ce0f4c5f382090d1e0c923a1c4510d151a3e5f382090bfa2db42ac868a8c9701c43a18f088c53294c5148a550d6218a2194c099065228ea314ca53148618a432546758e9e1d321f1c3af07c6197434782f50432338c3e988a71156243c459882915422a0c4fa89bd14362ffc1c6853d0a7e011409786748fbb171c44040c38b8e030a3e9c219022d1dd640385830fb11dc6376852f0b1a1e8c3ec876d9e9210b2004c5c700110b4620e82d10f3d1c8e1bb885e8e430fbc65d46f9809a2afc297858f1972129c21580d501ee0492363c7dd0a95061e1f781868d730db46a2467f9d6a1f8a33ac1e70481008e415854b05ee0be4478881111b2008a32bc46f08922502321c5cd197d19061768b73114117563b08b8b0d4115563138625002913de5d0875509ed14063698010895b185c1f787f8887b1a1c5388209040200ca0edc1db04150646309819088632ca43d38c2e812b1d2c04a425f96362b846d140678b1628b41be89a50bd2283c03290b3160a19841eb80670532374412f804d1bcd0bae175808f0a0238fa04ac35705da0fac04a442f92522bfa05dc1e90176059a207c4fb055a21021cac7af14e90da61028bde833f1d4c804400996b2002474340bb8f4a1ea405d40fd81fa19d433981e9033d0d7653386b914d504e62b88f6e807f00fc09c80fe86ab16142af8de901ad0cde6d287228477018411d42438686090a15ec0c90579022e3dd808a85bf0d0c59b42cf8cba230a0a7c6a517f903763ad8c14810f0374043413f827e021a09cc139010d05160a280868207040c04340d381a6021a06bc0d7010d035606a80868297052c04340b98172021a052c0a5010d006e00d814e8587286450e8e89144d0afe51a85c7146109ce2de883e84bb2564601422d81c217d45e342239f421fda00bc7af002e1cbc39387110f622ab45258a6115520fac13940db8f621cbc3888727002e036c318825d057e08b4111836884bb09746e182c3148628ac49f8a68858718a4139864b14a509ce57f894b16ae1fdc3d7902881b71c9c39780170e22370c06d82bf045a088e1118338845b0fac52142238e960fac1118a2a81b71c9c3978a7d1b86004c38887af045900ce2fa843c802f1ec400b83d90e62004c64c872f0e4e1c443d7803301b63e84554822d954e1d2c3fb895d12c2253449882c3148228c47ae8a3481b703942fa8583127224ea019c731002e174c3978e930f5e004c6858c9900660e7c0b88721153e2f6a019c0170e621cbc74980330f5e2ab4393801319321c441f08271045a09d4381840503462d9c04382731276039406d42738e5e2ab400987270e221a0c33f843108fe29dc06d422d87c21cc400b872f1d261ebc55687270026326438883a302e21c8406d403384ee080464e903111bd005e39787270e221ebc3d883d9002e16ec5ce8dc300be40a4662401780263264398872f0e4e1c4400b8e8f0d0624bc25683d90065036e8158a9f178100ce3d887af173a017c06d860b154e342c11685131b8600cc3a58f9912ba25844a689310fc2103c3ba422d8cae1f2432940db8f621ebc321895d129a395c53a401787b21ec43d78341002d017e56887fd18460b3a019caa70e963e644af895d12c222a44a689310aaa1dc47ae86b11469005e3938b9d2056257c45490508027326400b805f01b608b40098473086a039434180330abd08b63d680db81b61ed4008805f01b61edc393822d1555036e38887271932036c00b805f04e60b7c19b8011045b1f043de8341045a1b1c74686ad14750cde5678ad314fe2b04536874b160625744b0894d12623b7454e843508ae3acc54642df8f662aac02f87270f820d041a78a6b0f7a1a8c3638e8d145509ce39789b715ad017e139805f04f31eb4857427380be092e5e787b515d6290a02fc727103a017a0bfcbaf1441017e393805f0283370c569405f8e5e005c06d8c9900be05040168a9d15ae2b3c560874b0ba22ce20a0ca2d0b1615d4555405f82821cbc00b80db005a017c54e8ad714fe2b3c5608a570e9617441da8be319210506397801701b61ccc3888f8902821ebc5538aad14ea1d2c6bb817f12ba25844a689311de219047598a4682ff1fd4581860b1aaa355a05ecc3f06b9005e0a3801700221c9c05e817f15a608b41ad8a54845b0d041b289b283130d3c535417f828e005c39780db0e22050405e8341028e005c57390130d8e28ec50187d282832b5c53f8c1d159d02f60a38727017a1f0456941078282021a05ec017028e02f43e08ace817b051c06d80bd15e629fa05ec7110e5e051c60e80bc81b324543a28320817b2bcc56b40178e4e051c06d80bd01b212ec3818107002e08b43da81e1040207ec125410781b21ccc7b540d9817a1ccc61f80db01b2041c0bf861d04f105fe6898016820f02f43b289b5002d03661398394817b051c3998c3f193202f40438ebb097a186c2db816f0f6a2aac57187c0817b1ccc61f8c99028216cc0a3860b0e5e036c3988711017a1a8c4ee87b501b21efc56b8f3314fd036639380db06823c8c6869026817b050461f85b30c3e186c30587b50312036405e8107037a1aec0bf8b9d074e0b7c18bc3810f810b7e1708ad68497346c813418985be) (ReplayFast.packedGroup 6 0xed43f184d1187a025c45982ef104220f4161886910ea223446581f5056202d40e590a0818b253476083b50fc63bc445982ef0a8a03144658137031a0842335c94d076a1f8c77884d1187a025c459889b05de31b41898361004e0594410883d10d2214c446800707e7151406288cb0422075e1f983f503ae1b02108cefd203208440eb42df929a0ed4088876b0fc63bc42688c3d012e22cc44d82ef0b323a242e688ed130626e4410883d1072214c446800505be31b41898361000d0b7e4a683b50fc6173477884d1012e22cc17782df0cd51b7e13f8efc85630ed4177838d12660ac413f466b8586232a328c5bb1ad623b22cdca970b8e2ac21b7c65d15490d264ea899d15f50b7e2ce8d89039624ca161c28b1fa20732108c07b026d0446459894d05de2bfc1f38beb0e223bf480c82610422044433382c30f5a0b7c54c802d0cba19ac54942df85de25345f58aff0e2222cc1f38efd04c2084408886670586226c4bf901902ba1344699809706020e1c1a4859905be25c42ee862f021d0b7e1f388b3129a2bfc088834905de26fc80c812b17d616ec2db87111dfa098410887ad11361bbc3058667076a0bbc18087b10f5e1c2421c861f06de157c4c580bf0a8e0b7a1b7c3870b1609621a4c2ef129a2fac57f871111660f9c77e8261042216ec44d83b50f621c24386875d132e156c2b1858b017e0b7e6c7830e8587226c4a683b505de150c74089b11d120b0c3a7802c8587226c4a683b50fb60dbc557804b05850446108876b129a2fac45983e72032057457f84d105de34cc04b889b02222d34437411185be25345f58aff0e220844088835906861dac45983e72032057426885bb05de34cc44d83b50692012c3d88a5f14ce29942c58d4914c61eec2af434992da2702088c35906861f6c2a182df0222012c3d886de85bf1ec47944211929a2fac45983e72032057457f84d11dfa0bbc699809711360ed41088027015220f441c883510ea223442888631b862c0416f8c6d06b203443ee8545026e01ec0eb88ca85bf072c0fa8beb02ba0f9c180838704722c946ad827f117a01ec3a98b57026e166c3fd4211861e0c4c1ab80290396370c41e8b010ca1025e10889f30692282404b894d17d616ec3e280bf05be347a3e2cc7313e919ae2ce88ca8693016402a807700f2015c03a866b10b21f0403c807700ea016402a8057069227a43da8c011b051eee05f831303c601aa335c94d076a1f84388835b11362d140f18c530d0d08464a68beb0a86171c4fc866b04222822335c89b076a0bbc335854513ea0c3c3db834913d119ae3e289e105de0ed42e3894d1de21c443dd89f911362d6446587d3018a0c4c0f1866b13fa14046c3868c8fa70bbc465894d1de201dc03a805511661f4c4338889026e075c49947d385de232c02b889b10e62fc40e6c66b03991f164a685c71de201dc03a80551166226c1da82ef06be0f9c1878efd203203142a28137119621a45a381d68c0f01c403686068ecf1bbc40080510ecd127e0a583a288ef0d0419040118afe127c2538477002111862b88fe1108615844d3804f010e01cc237846089c7138c035478d9a2618ac2d846c98da20042307c68f1dcd09ce30782728ca321d40fa463d8e5e2d242368d370fd60c1c37585348ba71e343f545c58c3e16ca28bc01f072d142e14e817900e5138e0fd820500e6041c48544dd8ebe1c241348ffa81b71eb406d4217842e1d5c1f68c8c857f1c74755900083ef06c41e1867e81b7017c048c7af0161017e26e87b10f5a036c37386870d0a082410084e308aa01cc225827100be3a4c09f839e80bf02440fb80db0dce1a14271802d009e0e5415f805f0e121d24286850320f612942c68cb289c700b44cb8cf8857f0e5401682610f62271c02f83af057e1b2454d8ab50fa6229a15fc3af09c628ec15f874b20f5138e16d896b1e32145a048c6e709ba1eb406d802d0d0e1a1422a844b0ba60e5c30489850122265a26ec7ad0dce036c01686870d0a252422a844b072d07de37381f70422374439789490d0a171438641f78dce03a40fb80e90dce133e6e8872f0c121a144cb8455089602444c2839689270dec016863d01c62ee46a2446189ba127a216c55f0ab60384582849287f7387c1ca43b18d16114404343978e121c3428484be86eb33f43b4429b872e00b208ec39d07fa0fec00a4119876218a2084c6ed100e14bc285810900e2138c16041098a160464216858d0dda201c3ec852f02122e24328811d037606f46828019002a10ac5e68ba308c1042628581190b1a1bb440387d9085a0dd44e2852f01da1eb43d7802d0212181c03681bd0582196439384610536007c67b809119c209c43e2429b8c162e94316808d19960a6c3a484ce8f0301c427282c08a172924403852f0b1a1bb43ec842d1a32047432c850b0c16196c08c8375138a1eb43d7802d19de2e94316801f011a069c0d08d6d05361d24267881d0e5639ea267cb9d052a133a08cc42d0b1a1bb440387d90a5e1e042b081191a311e0640386ed0f5e1eb4216858d0fb214bc22484531052006408c811d17da3f2432c878101220234316478185362a1c25f89af0f020a3c3864829977a0244286829a885b14bc40386ed0b1a013c3d687af085920762978807179a1f143d147fd9a9630123e9c94d1d110ce64e68a01132a)) (q (ReplayFast.packedGroup 6 0x1e3419a870d20de0e5430481df05260a3c12b80531c3e04a41928a0b12b6021a12bc6ef0f461f2c12b402986a6010421c874900521ebc382829902920e941d183e1034e0e9c2d985bb05c33b7c556429980821c146f384bd06a61d7401a807101461cb43af874900521ebc3d6802103320e54581895d129a0a642ad85610b760b847238aac85c31ebc3d680210f62021c0fe81e1046a0de43b342998f921f343e887a305ca0a5c14c831f1c3d00d61a9804108721d2401487af0f5a00843d88f891a2612dc6f3870507ea01cc21a8ffd006a292a020c3530f5e1eb40108069086e3e24170878d0b621c1c020839119ed0b861a984371ff61ebc3d680211f120664034839507e200a47058de707ea269c21a80e10f921f344ec87990c161c4455683af05c110de396894f0e12382c147879f0f8e1e72034c7af0f5a0084452826700d23fec0a185b7092a05e41fa4353805202463d6809080531ebc3d6802101da17a401487c9141e379c41785b70e6e0d4a07ac0f50b0e0f4c6638be7170503d62c380f4812f0f445e8809688131b6403941998f621ebc53041858e1a1c3c5cc8199030a10e21fac5630abe161c6f34391803e267a1bfc4e3040a07ec56e85af00e6100407f418d834a1dc205ec9490f5e1eb41cb870907e610e40c687470179049e3d887ad024e10e21b0cde104ce3dec61c42c78dc22e8c53841a5809604220bbc8070dc20dfc09387af02ee2a1c31681a482ef19340bb87810afa01ca0d2c8070dc20dfc09387d901da2a1c32c80150efe0b1c3428687034a181c7858534834b078c2dd87af1ef60a745df8395155a0d044bb8a4a824f164402987af01da1d240dd8361024e0d040d2839087e7177c010439181da201c32a85bb0f5e0d7e02a829b130e292c5198aad0a0e2982118c055053629445338231132228e42048aca8673294c51d833915a106963dc859100a606ec30581a7034a06840908b4f173a1ffc4af88a92135049e0dd88070b22049c1af87d886c306ec403859106f62714093835f8f0a069432c432f8b6a35fc51c42e785ce2b22189c3810f850b9e567865d05ce2b3a182cf7b1ad50b9e53f8a3f15b229b216fc49714fd0b0e53f8acf159229b432e82e885771ad4566415b87160e4c0ad8e0285631884311801485370a6c4de82b113aa0d3c70d42b19bee0a6e3d789bc85171f643b687a0808f201c00b80470f32149c4cb8706805b00b42c1880305350a06403802d0bbe2fb42c1852f171205cc222414585ee1bf2088c10701fd023e13b826f028a04ec25a8072811b0234047811d11bd00d61ca803512ba0444556403596062982012c055004a00d45894249893219fa02ac9f500aa12120f5c571150101e6347856308b2331c1924077827e01ca03ac5851f920384593405983e619da02ac0550f81015e1b5824880ab0d3c4f4807900ee01d402c805500ae1ed46c187bd0d460d6c4f2834103d627846008e8d13f908560718ef304063f220f5cdfb03d50846224855a83eb1c9c3a741eba08e28220cbcdd1032e1cd439786850c12133c26a905317ce41ca0cbc197065d075e384879b13860aec17341cd85262f7a0e5c803087d06367bb85c482bb383c10a8b9309f211aa091c4370c6d031600986c9173502d60398f7b1705025e0a1849480671a14343845903f60814019807280f71584182892480532854638400797461cf48544005929a3bc41da87e309a2001c1458029000a025c45982ef07ce3bf480c81cb02ba20f449080b51196167403d40b58516397203dc007129a3bc414583b50fc6134404b8029107a2234410886911660bbc4d480b5026e01ec0c686de804f047c091858f00a5001e44d82ef076a0c4c0138005012e253477887e309a20594003866710de0bbc459894d07ce34ca003c89b05de0ed4189894d0fc605940138c6d000e151405681eb129a0ed43f18ef109a2025c45982ef109a214c4318821050234cc1c883f50b3a04da003c89b05de0ed4189894d0fc6059477884d1004e31b408880971196001c1b080c113aa2b2432f8d92800f0bbc465894d1de2226c1da83130fc60594268802718da0014088809711660c040038ac9139221bc67282811a661ed41c88ac501521994331881b103e21a4429888d03ae3a240684007929a0ed43f181651de21344013809711660bbc0c98167104220f44348853111a001c4d485c70189001608880971166226c4a683b505de3bc43f18c3d09a207d42a182110b3217340028c6d0626009c05f8821107a214c446800706c2341c3288aaa800b0844459894d076a1dac61e87e31de2134404b85cd005220f444682b10b3a21d417788cb000a0732108c1f50a8625341da87e31de2134461e809711360c04161866b0052084411c835f1c3e32dc31785dc84230b0c335894d1de21c4c1da87e3187a22cc10842c3870e0c044a681110ed63bc43888713076a1f8c2dd81f50a86134461e80971166226c177899d156e2b2481382270bf2140434386850f76078c22c8def0626138c0b28821107a1774429888d0c5e001c08585690b2907d64a6809702220b0c4ce876b153a275c44288631d820b7c1da87e31de222cc44d82ef000a07d41f9831285870b7c4a6876b1de21c4c61e83b50fc622cc3358005042307d40ae89330562072c73e888883eb00a44a68ef10e26) (q (ReplayFast.packedGroup 6 0x2e94220865d0d52012c0768aad0b8e0b84750854b057e2d74489871f11de0bdc4a88ec30669012e32e83eb15422a444c38ba515521d2c3fb895f12ba25844b2891111de307c43584ed126220b47f782a9172100ce3d78013000e2e940cc87b10f5a00cc0258dc317b21d2c1f587f712be02840588aa5100619744358ab9113d02860cc87af07d600cc0258dc317b21d2c00987f712be22a44c38007174a1ba41ec80a1149600e455640338b22001c0cc87af0f5a00cc1bd810d100e1f6408d8aa6828b00244ae411b8f5e03b455681990f5e004c51982190dc21a8c5d2811b0eae1d544c38aa115222a0c55285c70cba419415f81771726119c0a284ad12be2574488894d09da2cfc7618184828b01ac03f8145005a21ac4a88ec282ef246448e894d12c23b0c256812780d2008208dca331da62a92086cdc30c622a9c1f580758e9628cc10c834b0666263c3fb403383321ebc3d887ad0066370c3148aa7012a28ca019c7af0026001c0cc87b10f5a03b4019811b155a01d4093810d1495049e2cd8230821b0bb45d2865d109224345a982e080eb0ce456240338a361eb400b86e1100e001c3428033052e0b04105852d003e116a019c8070dc2049c3cd400780261ec43d685830066201c1858a7d0dc20b1c086804b000e01d434286870e8e114414b80d70f3605dc2af410d821a0b1e18580330b06193c163430b8f5e1eb4553803306160d1c37783790ee90d1e3d78a330f5e2a943d680330212046c3d888070616128c4e385830c9e03b400981990f5e2ab4769874906c20f8c1ca430b806603b43d787b1061616ec086804b06bd0436019830b0b7603b40cc87af155a292c50d834707d6088c63483bf021a19fa185c0330b0606643d7855f017e03b4111c987155a00f452540338f5e1eb4019822301610a7e7bd831900e5088e2c1829e80671eb411186e9002e00ca111ca7d03321ebc3d887ad0c622a9c5548a330e960fac1a582190616088a14dc95f0f4e246a0a2c29b0289015602a8348881f015443740098536015400444098536015473740238536008a1fdc29b00aa19d207ec055053603f21fac0550536103a1f9c055053625ca121c29b00aa090a1c8c055053622ba11dc05504750aa614d805505510dfe02a871482c701540b142838536015414140c3853601540614353853601546de403d8536015401e43378536015454a4157853601540ab433580aa2602194c0550e49099614d826485c3015414d863e80730a6c02a8038856f0a6c02a8b4085330a6c02a8504851f0a6c02a8a848503015414d861884b30a6c02a856684af015414d905884930a6c02a8d4082c3015414d8160844f0a6c32f41ff80aa3e320fec29b00aa249a0f3c29b1b11061614d805503cd051e14d8dd682530a6c6b7411980aa0a6c19b410f80aa0a6c6dd40bd8536015415b40a38536206a04cc29b1029025e14d881881230a6c408407f8536015457c406b85360154422406980aa0a6c42040678536015441140658536015441d40638536015403f405380aa2082020c05500c500d602a8838805b015441b402180aa20d200cc05515f9004e010801300321eb401680908043004c00c87ad0f5e0fcc8478021189a2fb43d881470c8a1164019806b087a252428587090ed23a2c08c839480331ebc3d680210b0631341f98019028e19146f484590a3600cc21e80bc80331ebc3d680210b06006402586ef0eea0a041bc84c880331ebc3d680210b06313400c8a2d034a049c6f040198f5e1eb40108c4d07e6423c5de8583009e00642648de70c9e344c21c8c1480271ebc3d680210f62004c53e8587006a010402980650162019c2dd855b0abe1124072808700e62e6413681fd09ba402a033c7ad0f5e004c0208199004229f42498587006a014c05887b100ca271c5568aa3154e2a9450d8a3300623b4c3a48069072901963d787ad0042004c2c380350082014c37983790fb2203403284731f121bdc5cc84632102080c49b829306461e245888559093901963d787ad0042004c2c386f300820de43ec803500a620343d884930332156c2af844901ca021c0398b9904da0c446d6908b072a2e743a4821305ea08341a68a1a80a717a45d5907280831ebc3d680210026161c01a87b10082025c2f4806500a6019c68785b30c16096204bc7af0f5a00840098a7d01621eb43d887af0042004c0208a4b0de6151c55686d50f5e2a8c02a829b077e06641f585870f5e261c50d803d036e0922020c7af0f5a00840098a7d0f6201042dd85e90462025c82f87410652370a04bc7af0f5a00840208f890bd2387c1ca826f0b761ec413381850e9210e45df85a9074e137c1f082e080831ebc3d680210026161c01a8a7d0f6201040588053173a40ac314839503321ec43d6895f12ba2274454845f0c920d1408740538f5e1eb40108097081101063d787ad0042004c2c3855f14fa03b470f839500d210e40a48f5f169d00d62f38b82805328ec51c80991479004e01487af0f5a0084009806b006a3e2411389690f1a12dc039804101ca0804088810715ba242a020c7af0f5a00840148013006a3e244b4878d096e089c035837f00e6082c1fd908902862b0c4f840358052004c035820504120a440ff829d1622127c1fd40298f5e1eb401087b106a601043ae847f006a01c439680a30052) (ReplayFast.packedGroup 6 0x77c100907308b234da19ccfbf17bd0ca674984590d160c742b142bd8ade2c9a109c3250642081c574421184220ce209cc6eb057903d610880f481d7019c3ac408f85ea0ebc63f8d030716084c075407784ea09bc0478015096212e403b40c5818a04e214fc71d005906662f88071053e3ed42ad416d96de03d2062c007156e03141b28a34818b0ca40628ab1000e2adc1b38a1d01061aea062c199018a05b453140df8b12037c1cd4329800e2adc1ad8a4c822b0ddc375811483b7223c16e416d800e2adc35387b5156504e600387c1156d0316003834f156d013e3688b9b0e2204e47ef8f6f0b0e162402788f90e5e32643da80c508023c1c0b683e103b505b606287b50da22e6c0278c990e621cbc7b785890b0e3f7c09c871102d903163688b9b0e4e115c45d86ff018905b60b688f908023c1c0ed8e7b1739031602786d108ae1a2423880c5048e1a820b6c17102da3c1a0edc5bb0bd6342c19489a30fbd013e3688b9b0e4e1b447b785890b0e115c5cd804f161e03942b1885506421ed41c240c59fbe115c3688b9b15aa22ec27e8d8a809f1b447b78589009e115c42d868903b635b44a4801f0da23dbc2c38fdf08ae2e6c06283490d4211d426c43498eca362c34f84a0868f1c343848cb50a123aba19cc55b0abe114c2008072866b01e42ab868a8657157c2ad80e108b21b3a194cad714de212c513432388b2183a185cb650ab90bae1a08e8d14210b8610f83e906550b660038ace85a71b8c22b85810a5e0b2c2538205009d0b2e2c08f7b1bd50b261888350858f3e9c70c83691ba10b062b88dea857b08146f842a19dd600f2121c3eb04850a5625688fd00d10a2e053832c846708cc11a82c905963142135c0a902b204d2004c5d112be25744b188ef1212222c31b81b70011094e0b981c4846f1f5426d82ea84632574464895f11de17242a681590b4506e625682b900fd019603281b8844713bc03488e280cb019443640418a420104473403385da00cc59442219cae2dac4a8859f10d5082e23c8c9a83f7013475241538bf62f9c2f48fa702a6094a0efc5fb17ce17a4136851683971bc429584a6837708dc0ef875f0e11037e026837701be1c8a0d2c4750a4a12920cec6f10df106660038d66831b1d4403f41859ef21fda0bdc949187505de0bd8a1282af01ac43b8220824306ec7a28120823732d4201410981c62f9c3f48108821b086406d410986ee3f8a07ac0870abd03b63f290a3160903a60718377040e0c8a023c459008d036e7668c231ca5032e212812081630dac74640a1844a1c2a049c157082d01ee330868a80eb1b8c6f8405f8b121592023c73b0d190076749877c80273d3407f4007800e007400987af1a1606645eb8bbb12c624245ba87af003a2ab4009800717ae342c0cc8bbb12ba25345f58a4b0216011c6f98d5901c601ec49e40478f5e00745568013000e2f5c6858199177625744a68beb14960dec4af87e3074e0c8405f82d280670d14453401d8332007417a839501d20bb46ae401d81da1ebc00980071a1606643d887ad1c86257c47788a9008e2e9443580331a162a8c5508aa715222aa45258c650b7a0fac2148095143617fc0778a3306fa0072019c0ed0f5e004c0038d0b03321eb4074805f15462a8454880330b7a1b0c2ff405f872a1ebc00987b1000e342c3d68199154e111c32e83d91549011e3d880ed0f5e004c0038d0b0f5a390c0238aa7154603b407483950f5e01d45548965105a2584498819900be1d2c54186af1806024c3888a1b0fe20d341d389e68127258c48485bb188e286a03ac58b06f624f46ac87e915dd017e07680070f5e1ec407a40478f6203b43d78013000e342c3d68e4312ca20b44b0893112ba23244af88a9113a1f6c0cc804710d6261c5518aa1154e2aa40198a4b0cba1d2c1f58eed068629f43488e8300722a0c6018329098a16fc2d0404b814621a2023ce4312ca20b44b1890912be22a444e895d1496261c5518aa1154e2aa45bd853f07d63bb421483430e96087474180910146217401c80210a3a16fc5c78cf1035e03ca01cc3bd0b5500ce1b78aa6802f2d0c5848430800f001c69880130f5e005c5504023868605844548038802f06641f58023000e1ebc3d68033002e011c06d83d90161011e2c688070dda04241bc87d8802f00cc3d78aad002e00cc5ec80230b1a1ebc3d685c7008e1d243a58dc3100e1bb429781a50515011e6628edf0e220efc3a088070319005e0198bd90046001c3d787ad008e201c0d280170ee1011e0cc87af008e0bb452540478f62370c3a587f712ca20b44ae894d12be227402f86e70f5e004c5d287ad10d62dec33280170d0a1a1c22a844b040a07ec052839700e6077c0498155033a1b5455682d912ea276c04880208067008c3d780ed10062aa401986e708d900ce150880317b2008c3d78013000e2e943d887ad0e961fdc4af889d1572072c7818295074e21ac651865d04d5008e3d787ad154e1ebc0258db515061ebc0cc800700262e94019804b15221ec44e386b7130e2a8450d804507d60af403a8aa901da2ab42e38047154a1974220906500460afc01040478f5e004c55080ed155a171c0cc83eb000e2e943d686e117921fdc3a48046809708e401987af0026001c0cc8a9114362a0c0258aa507b2292c06589230445012e5508a91130e))))) (q (q (q (ReplayFast.packedGroup 6 0x8041cb42e386420c9410382a484571b4c3b1822b05c61a843ce843d0d09138e1d383a9126a377226ec23d034e0e5410c84dc89bf3e8c3f684971f4d13760d3834b0419136e228868488e71b4c66743bf874e0efc3f889fe88d716ec2a54115886204541a543f18f52183438b87f486d71c845bf807e864f0f3474e8b79064e0c84192836b1dd10ece5b4807f00aa00b40f483b286171254239801485a7069c1f88387061632aa165cddd034e10c4763422d8b122e0a0d7c3cd0d7100060d3860d16d2377421881d9000200e40f38034824f06d40d781268437232445985c3025e1f9a0f2c1e5147a1b2c545409980d20dfa033c46b11a2235404c821b00cd01d603a822d1746316203ac2d305961cf403a44d98b8e14dc33444cf8d0a1a2c375894889972bcc52a44c98a6e3674744434b8702069c1a5823c898b1dcc265877680bb11d4259405b80ba016a0aec6ab02b90006178800088071ea420140779dca01da25fc21501bd12f603689168977166430244b98b32180200dc599003512de2cc84be82a316640a840c58b6e0312259c5b1018912c62d980c48297052c0624107820e0312252c5a90189128e2f380c4894317ac062449f8bde031224ec5ad018904f609e80c48287050c06241498292031224cc5e90189125e2f680c4892b189c06244938c3e0312247c61d0189122e30d80c4890b1794062447f8bc6031223ec5e1018911e62ef80c488eb12ec06244738c4a031211dc4bd0189058e25b80c480771a9401d405b80b608ea011c3eb00450576005815c800300040b140fd8cf603f21d5c5c709e508c629b8230821b0d2c086411b859a046a05ac58101690d4e37283aa80f31a3c03c419d86da0672015c02b06a5118e038857885130db414441a58dae069222fc36b157d08b62c4822c84531bc4114418983120502223c5fb1359060e399818286bb0d740d3444188fa0b6221ec42b091d0a9e1ad82a6886f1edc21844358b7203121c7c38f01890a9e21887b7149507b60a0825105b207b40a641cf9e0610c41a682511bba069c78983a90676309c4ae8965116620b41b8838b00721054057827d039e0a9a1cbc425072d0c2e1d489a0800f001c1854213800e084a218c00711fd0276003809c85bf001c16f4055800e0152161c007058510a60038b388823001c4e9440f800e2812203c00713ed0f7e00389ca8783001c8564399800e15721cac00707310e1600388fa8707001c4ef437d800e40e21b8c007209d06fe00381be86c3001c82d4351800e3e7a188c007204d08be003822e85af001c5b042c9800e2f92152c007070909460038ac08393001c40741c7800e0e0a0d3c00714d90556003880a829b001c5464147800e1652091c007153904660038a248223001c3dc4103800e1bea047c0070de901260038ac88023001c56d4009800e10745608ad7153a174440580090c16183406280110e9210e459c84df02920f842dc85b31dbe12dc38286db080e23ea008c00710162b0456b8a9d083a002430680c50c26184430585d1133a00444a8894b12ae23bc44e88a9116220b40248a7f16720f9c1d78119022204ac2dc85b3011e12dc36d81c700e60554091807f0566040c1c5412390ca051c09b80a90a9904460038a7f071a040e3db82de811f001c53f83e715ae2dc42dc8b5f0b6612dc36d80730e8a04447a6842502060054536839b07fe023a08cc00715ae29fc1d783e71582183452b81190f6e23fa024c14d034e0d4409180490db60d841cf41a79dca31bc13b826702860e8c42a82d680930d4409186db06c201220a6c2c906221b6c09185b9096e409474980488247050c1ca814a80932dc43be8b5f034e0052008c00715821834062860b083a2b5c54e85d1133a2fac44087e314ae0d341e082c90622072436d8ac90b2e095c152837d002a137c0a4814d034d0026003800917763242004c007153a1744798834d07be26743b5895f12ba258c004891111de21fc4a68909018a2fac3ef87e3182218dc31a8a570e220f0451281ab0822144c2658311005a103c091883311ca199c33884330cda27dc0248371096615fc0088a3f0f4603541288cd4883b001c55544138e420ae403444038b42169c0c78f4087d3300455e43e38f8230041ad8a5087bf0f0c0da8c4a87b3336c52e42e7800e0b9a1dec4a90b490d261a48fe68737001c7dd89ed14d901de38480770e0d0e5e06980fe872b2bdc28c41a7834e068c2dc88ad01fd0df62aa854886933f8427083491de62f847498f8286f71f041ad8b34846f001c404823686870bd466e8e12861f213c079413585da0d0c5dd833b03b2309c4af895d16d2074c44e88c90b461684057818b084e025c433826b061e04d21bcc50f0a06194a18cc4e506310dbe3838af5096a269c039436182fa0f7a0dcc8fd03710d7e177813110d62df21a6c39514fd08465f38210832b195c06b842512fa03fc0ca848a823b3a2c386870911be142408e42a385ca0a8a0b2ce210c6e00840b2830f877a0c3a146c3a71f4e107426081b5004101e62b1807908b21a0c839428b8e4e1c2462c87071c163fc2055c0ab05150a2666388dd163d09161b68cc711ba1af2091cb59121e152c2a987a50a76033c429805305120a3433c40499b9a048c024841304890d26071904283bb1fc40ee839c82a717f40a941df8e5e) (ReplayFast.packedGroup 6 0x94404784470ae23e9c50a807d039218343d9872905b2155c3f8826f02a6029c4af895d12ca22a441687b704f619743b582510c1a15c46ee8b6908620e540d382ed1dda076417083450072087411e86a303ce065444989bb0231029e3fc83e103b901f624c8a1503921ca43f880d71f4d0006000808f00be01f407684370a86017c00f82510f6e0296306834d07ce37741d48cab034e039c3fe895f12ba259419d88a9043620b405380d11b7e0c3a03ec08f0f6e017c047849901f2182c00084311e062e740a88ddd069a069c1d48ced104e257c08c889d195a01f2000c08f0f6e023c02f80ff01da012408f85750216007c1288ddd029a28540e487290862069c1ca8ecd05da257400084c11f4e155c13785550f6600e435482d880733604620823d03c60a8a000c4311bba069c7668965105a00e4176895f113a3a0c5b4854300020084164822704ce3b941b780a4823f007c128805f1bba053408c87b7036e0d643068b69034e0e5476682ed067603c4413895f12c625941dd889d11522424416851502ca106c657806881ff023c02f801f093203e424a830b0932285413a81c901fe1ca40b18fa881f3047c25884b30aea051a076c05f0065039e16581a7170e2262070c4b50e0d035e0b180c5013b15240a48438811f017c20e8033854e1f0200fc25b003e1edc20e805f003e023c01985f30b02156c2248e31119e027407080d7016a1ed47c88b0504da19841a381e0813b017c00f87b5128d00ce2f985811c6203b4019408f883a022c00f85f3011e161407c86dd0656156c06b80e10cfa1a041178b2703c20a4c3f8408f80be0dea00fc5f3003e1614047809d100a14bc32d81bd1676262204ec09d00be3774047801f0b0a17cc36e80ed017e03841a68f91016a0ea414982cb1efe039c44c409d811e007c2c2805f086217cc46780ed0b0a17cc02f86dd045a156c070807308923e4414e80d718ee1efc351801103f60272076ca15045a03b47d440e796ae1d247cc408f803e017c2f981511bba023c1a6841d00fa35e40708f91160a0f5c6428293034203e438485930e1a1d2425b84f30935023e2c285f3085a107403e8d79011e038406b80e708b906866f3870c8333122c08fce050965039e13b8198811f156c19584590cfa3ea200fc5f3003e160404788050a5e1e1c222408f803e160402f85f30d36069c1ca81190282377420e8f1100660d341d488271b0a02163d982d880db1ecc00840339a1e00cc0bc83cf01ce0842019cf91050e01b4108401f84b617cc02f8151072a1074788856f023e156c00f8de908b2386439781a10aad007e2ad80bf00be37740a08119034e2da40e38431003e1fc41d38179104e0b2c77084ad16fe226c22e88bf0aba321200fc0491bba069c0288431133e007c10787b305b2023c019808504790686149870d0b2612da0a8c05f10c1051e6878de4823f17cc788848b1a1e12c2084c0c5034210e4383409f882a105c0d682b680f31ea42d3405f80f2017c3e040798ac201e203dc07b0ac501e608f87cf023e17cc03c858101ea027c1e983d50169027e7c880e5064a0c840fc82a480f3047c2f9810900f2051c0728f91160a0f346638661083a15bc2ad816d1bce1c1c3d98375196a027c1bc41479e22107208fc57f0213097c0d3825b04a2047c07181470b7612645f385fd0fd20424766860d047a257c4ae88a9119205441a683990eb63dfc148835082a309bc2318bbf02560ef47c5414781c615a208fc39504b6094439481a700be04640db811f0b762f5424c411f834e2e9c83987f105be0d341d389e7117e22f44598b57071a3b340958163018901e63478e190e5e01e40ef83cd198e198419a816c80bf12fc3db805e81ff10e47c5405f868212fc2b3805f142215f42bc80ff0f6a015c241806f038a0c042a18a1104720d9c50f8c011dc503fe2fd8051028e0e0c0b6831908b208940fc845f04aa1ed404787950edd017e2bc85fb0afa01bc25f83410a22038c0d786b91fce017c0fc856309aa113407b80ff0382047c123833f18c2070c0a8862b0965017e2bc85fb01c6017c2b38323065e1ef202fc45300bd15fe0e4825e8afb1f3c2b383670ace096c511857900de01c405a8c35142d15e62b384bf0682331c35c8321063e03940398203142115a603e841c8acf12fc2b0c7b70839082e1058014897f0e6c1a58be1083a0e6c1a584bf0ac20f622b2c41d069e29821ecc34f07b2299a2b0c39b01d20d2a2aec3a71f4e105420b84c1056f06c415b40d1815603422abc07317ce157c0bc87f08aab0b24384455382c61c322a4c14307ee31bc0a543f784761c1a0c2c3f70eae087c0c2454799d6031229acc9f0d321a5c10f828287f71abc098812f026600b401a83fb193e025c33184670d2d14268418015092612ca25ec475097a14220c6c753031914b666085d7189114663b285188a43148438345278e0e099c290c16300e513962728c928a3b197416c451b8cba1d2c6a7451988ea1c1a28bc1430961142627c848f88ea123c2594305964e0384182450782c612ca1bfc09106fd14160a180c48a071ac4356823c8a033e9c1cf44fd88fe12ca271c4e313d512260a584b086db0db424444f988fa121403944f38916139609584b0887b304412842018b422fd431b41719fc211442ba8fe11d4e138425d906702e2)) (q (ReplayFast.packedGroup 6 0x37442368685190a1fa4330844b0d9e05d4027805915e605fc529405990f22952027c04d019500e600f80410036065c35186eb0625006e0138041003e1cbc027809b00b232d400d87b71cf1006e042803900360ce470c401b9f4e0f4422a864b003627c2047c7f106d21a1a036c7b3004f010400f800100da019c1a0808f0e5e1ed4053814102460d3416c83e70e961fdc4af896112ca2274498882d004e0c446ee86eb09c631f46e8868502320814225858f009a2b1c07b80d30249009e3978341032e015c351823d06c60b6c08c8777048a144c03785f708aa3e4469b88c509ce0e9c18e84b5083203dc0d58026814f007c020806d011e019c3da80a706b615aa053c7b50e5e0d0402b8a11048a01bc2fb852908aa23142738967096a03dc19f811b116d023e0338041003e1cbc042809b1bea34441ab8ddc810b1cbc3758c97058d01b6020801f00ce10c41cd86390695019e3e0841c80b31cbc3cb870917be133c0d98e18809f0104397809b003e1b445478dd108aa3e9c16389490239010605387b7009e0d0402080490002048c0a080a7003e10c41a580f90f662c1416c80e701fe1d2c32e853705be34a47cc404f814e1edc02080490002048c0a0801f014e15dc0d3804f069a0b7c3d982d90cba36144af88a9183e21ac70989430a6e03bc232848b0ad9013e02081a7072a0124000812302822da400f80a700da120c0278537010a1fdc4af895d12c225944888c1f119224c4416811f05b219747ad818512862e4464f886b09da0aa402d82ed00f2016430b85a1102e00ec211812d06fe19ca02cc65d00d2019c438843b00b102163a580848083029c3db814b069e0d94053808f0682054400f806d090618bc00084310696297c4bc80f90f662c1453480e70e96197429b80ff1f32296c4af895d12c225944888c1f10d62324498882d12862e4417e82a900b601e402086170262205a03cc61509e21682020c2fd05f6055c03382d508460104097807881ff0f345d380ff063d0546053814b0f6e06220a5c0a700da1efa0a3c41b050a105a08fc7b3014d03fe1018bde81f30e6c2b9834a80bf1ef402f87c081db00443de40a7814e1072020c4c50081029e3de87c10022017e1a787b506b9007e000805f0282007c397811f05b21d2c20e80a7069a0f9c62b895f12ba227445980ed1bba0bbc1d4838b04c21edc38681a720a6359462240ed823e017c0a082d90e96029c1a68c5712ba22cc4af88ef07ce007c000833d02061074397812301ce081c29b8d370866414c076846b1c3103b6397870d04c20d341d3816f0715029e02f8001003e047c20e814105b21d2c397809b1bba03b4053895f01321fda076c5330e5e2f7c3f48150814f22744778123007214dc3978e19077e3e9c053843301da38cc08c40a79a6e078c622807a81370f340a940998f6e0e5203dc7b7034d007e000805f024605040a68b6908220f7c02480ff003e0f841ca83ef07ce0fb41a68fbf17be01ec0538ddd0f660b643a5809b0e9614dc07c851b16ba18542e4809881f3197417882f305062e5448c890f16b203e204dc65d176e026c234846705e20bcc02a401f81fe017c024800102460f7c2088141029a2da408f82d90e9605946ee814b08fe122c258812b09360d340a3801e829719743a585370fee257c4b08965122223bc60f886b126220b459f82cf05e60c240f782a90aa1007e23f801f00f6122c258805d04760f3c1378149002a052c1ce82cd0921059602f8049023e0b6432e81410e9603fc000812307be05943fb895f1222305c38880e70a6e21ac0b7c7b705bd05961e6814702a72e9c5ef815184de04720a3c74b0e22305c479890c823f1ecc07fc05f083903e61dc8b3e81db15ec829844f0e0e420c67c8e97084a0ac4286856c81cf11fc00f816320e5029e1e6832711ba3e42045c4810029017e02f808b0e5e30d43de87c10d4607941ad892d148d029608384b0808301043bb408f869e1a52041c5371a4101f6582852080f7122c23f84fd02c608ec7d380730912050c143405f8002017c04580830679017e57687c106ca0d9c1ad8a3d144629541e682890bee150201cc72f097a11fc01c850902c63e9a027c48b08fe007c258816302863e9c7c8403988fe1fc200fc48b09f90006000801f00721cbc5e18c59039100e6076801f04a2017c6ee80010e5e2f0c0e4804f069a0bbc1d483e7007230144ae88b30716098438687090b261e0c26d868508b212da01cc05f01da3774027834d07520bbc00f800117860724397849900723864642807b08a2107403e87b7047a0b641f3839909ba0236453874911663eda03ec72f0dca0d4c6e88c7d020e18242588e0b1f8a0c2a027c01f00022f0c0e4872f01da094402f8ddd009e0b6403e808f0f6e069c176810d047a1b946e88685040a11645f38700809f0004366873909b6389c423804f00be1ed47d387f117ce054c239829705221ecc0bd808d09fe09c42ea40398d9a1ce426d8e27108e013c24c87f10d9e0a740b785570e9e1d6c258847b1baa1a82000c039003e017c2a180ed04a2023c00087b708620292000c001011e15c402f80ed1bba00e41a683a907ce12642af80bf014e182c3fc895f113a1edc16540a78932210c22485710abe111c258812b203602e4301813d093609b43bd40398002017c00f80ed0092) (ReplayFast.packedGroup 6 0x1f400380b704a2048c02481a70c1a16f4602853705d2016c4ae40b78f82408c29b834f14ca299c600860d0b7a30145348bd312b901f64308251024601240d38ddd1d9a18342de853712ba076402dc8c9059234bc2d040078006006c0008301000e09440918395034e0d3430685bd0a6e3b341e6895f12ba258c47788c91212168c21e812b16f21df420281810a9a016405f847680b3257c45488ef12ba14dc118854d008202ac4804007931a00343948059174e0f34001801b00021f041a0834b07362b7c190817703f212e406a84d701c203740dd878b1ea61cfc3de4003801a006c0008007000603e403e80b71c3e016c1a640b78f6e03e439486e518fa0cf46e886850c761824102844b06a611d424f81070fe203dc285803f0c55016e000800d000e000c07c807d0065000e003800d0e52006c00080b700fa016c6ee8431034e0d341d480030dca31f419e8dd10d0a18ec0f1820508960d4c6368107113203dc5ab88f680b700040068729000e02dc03e801b131a387c3728dd100b607d4115898480fb1ca400781970dc6273c0b1905320e63284077400781a6158406980490002048c0068729072a069c03e8ddd08620bb400380b7069a0ea43fc82d312be25744b28261113a22cc4168555188a345c7418c9309da34b205bc00d0e5204540068729013a02dc0738f611701039e7d383a104de03bc3f8400781a6069c03e8ddd05da10c41ca80490002048c00d825116d200343b5860b083a184430980ff0f660b6432e80b7069a001c1d48109116a23044af838b082a315c159827d07ea076a05bc729013a3e9c0b580f680fb034c0d38395001a1ca405b834d00fa0d041a580e7092e058c3f883a701fe1fe42a3895c81ff182c07f40e78e52331c839849f163d01f6069800d016e0d34024807d05b2197416f81a7072a0004091801b04a22da407387f905d2257c4ae896312ca14e429d88a9116624244168c7f1c260b846d3821d012e219c444815b1c060e2413140e781a6003405b834d009201f416c865d05be0c040d383950002048c00d825116d21ca430586110c2603fc83985bb093e01cc13d8109116a2304483895f01ce2f1432e806900fe213443288870042110c415853b03fe04dc63f8393114e09fc4878b590cf2043c1278ed8821322a443581ff18fd034e09683e3025a003406987290f820d941b38c011472287c144849702c6042408d412d8066003406980f90e521ed43e0836506ce28ec510828900e2058c3de86a30e7e013422f88e88237125c394811a823f1ed41f4411b81fe41ca08bca970f6a266207cc729013a03e408ac49701ad03e62408fa7073e0e8c1fe826f002a01cc23a849f0a0903de07f84b101df127c03940e7836a0eb420b40d381a600ca01dc6110c2600ea069c07d135502de394809d079a2e9c1d1849f092e40f203ec00d0e52006c3ad85191bf20fdc3848163198e41cc24f84a5093a01f4293826d052209a41ff8325002a035405b82530351032e4848272814f173c266408f8b7a18345b181b9095a219402089050c6e102c3e040418a6e2d64020405f8a6e2d8c2de8c1a80b71f04575869b022a29a46478a5c808323242a6826b102d00ee0318127112a051a006c01b0002072402f825102460034397800f0fd637742dd803b070e010429b860d026a0b5a01dc01b0392003439787eb169205f4007805f00020c4405383d6801b017c07382d901a600040918141003609445b48049002203e404785bd0a6e1fd428d895f12ba25841f880b3122223bc60f803b119224c45c889430aa2168467a805b03a201e40ac84230019023e07c80ef00be006c0e4808f01ee006c0e480ca81f3039c008805f00920b6406980010246050400d82510392182c30686110c26023c6ee80f9069a03fc08b849f0a2d045e7d3801b0392325207fc4970a0d03e632e83e718ae0bbc1d4895f12ba25844358911113a307c45989310a7214ec0a78b91071633d415783b281ef0d341f387b7039d03be02f841c81cf017c13c40d380be05043a5827905b1029e14e863c80bf006c0e480a700bd032e2e9849f092e3e9c64a405f81da006c0e4805f014f003c23682a718a5026e39787090e0e25248298d36812b1ef4575835c811f368c24f8497198e325202cc3cd0fd901067d184df093e2db200dc04100361582027c6a7143d006e00d809500b22ea402740598e52201402c4085954a1a9c553404f8f820f8c22040418036201402083950e52013c02cc7eb00b211fa027c1a71752377417684310002048c024808f05b21974720834d0752013c29b886b0f56045c1a1864106be22d4451821f06e20e2c636813301e609fc5a3885c80b32ea439488051c822d243f58085190a01645ef40958036023e394875b0e1202164028bb1039a10fa036cf5514a1016614e85930e1a0c1c25b404f900a11fc5d8404180362ea443040399f7a12c2013c149092612c200fc34f14ba1afc533401b804e1edc00d81410082007c1ca81a700da0b643a580391bba10c41768095047a1bac39787f71ba2023c4af81e3074e334201cc01b028201b416c874b072a010400f872f0fee026c4af834d032e22a41cc86eb0479006e00d87b7004d006e00d80270f6600e40278b25086218a45798302809f00e4218801b003e010401387b30e5e15dc3758c7d011e))) (q (q (ReplayFast.packedGroup 6 0xec029845908a21b94393804106a631f421c813f0802004a029c6e508ae15c416081eb174604e46f8807303960934409403b8dca0202007c00f0f8209e2007c7c105b2003c6ee8049014e2da401d81a705da0e5412183910d2619bc72a403b8f821582007c7c11bba01240538385001e05040608713160201844a889531296255c488889d115224c45ab882d00ba1ed40d38395059602ac7eb815f01f9003e3e082790f82003c20e401b88f2009c025848f0115003e3e082d9014e01246ee83850ed600ec00d87b7014e2da40d38395001e0bb40c28243007a008c1c8821d015a07c4029853d03ce024444982dd1ce622fc4a687e10c861c7401040538ade11e4150403b8f8200ec13c80c08077006c3e08049015e00ec13c876b014e0e141288ddd16d2150c16c86ab00c6257c4ae8965113a253441681930b2e33043f080dd00a619bc4488853061a0c5415582f31b55018e20e82d90d561a8c6ee825100b60d3411e80630c16183403e804b096212845cc807316a20b941f08c5f0f35018e5dd807a80771f0420e87c104a202bc3d9803a80b71c840538b6905de001462b83e719da229c45f84fb13c60cdc16b80ab017900ee3e080490036150c16c8063014e0e146ee8b690a8600ec4af895d12ca2274454894d105a064c2cb8cc117d6014c2dd85c110a6001c0258481034e0e541658ce901a100ee3b580a71dea1c8401d842f15fe23344a8895703e2307c416805b00d2223c16e80991ce500ee3b580a716d21c7c38e80e10c16183403e804b096210d42dd84a108ea2fac039895112ae2d4460f882d07c20f0402d800f0075038638e871f0e221c8477a84d30fea104c093807f0e92008406e852d12ae144c41682d081bb064c2cb8cc100590006000817081b7000425d400980020022069c001046d00be000802e819b000421440cb800224da063c0011ec90306000837c817700040df40b7800240d2057c00102a902a60008a6e814f00044ff40a380022b4204ec00107b9026e0008aca811f00045204063800219746ee89ff16d20d341778005076a24644ae84f700b6396c035806300fe2144446808f01361f8420788cd12a2252c13f886b116224cc0ac83b681370ed4177871f012e33042eb894b1cce23d445881590a9d023e00089ff1bba0d341da8b69011e025c3f0840f119a254406081f1122203f204bc71f053d023e1da82ef0bae031c733407d89461cac06b404180821e62036c1130d390106705870680370004020803300360df202ec19f030e01fc0c684ef1419010600080330012010402e85610861017602e804100360124091806d00020b6432e81231bba27fc5b4841d00fa023c01e807a811f000429b89ff0c5e15145f587b712a2252c0d3839511522d5c1fc82e1081101f60008ddd13fe21244a58899070a1f84337830c80bb010402e406d85b2012402e80011bba27fc036800113fe19740418ddd00ee2da41c2807d0a7614e401a8097017607a448c895d061a13dc44e828e8107176415f407d8cba232c424886b12322574486894b02c213dc800825880ef0f1c2ed80cd1ccd01b638f8061878a07c4466405d883a3774176807a80b71d5c15a404b82862e6404e4039891615dc29780390ca501065e7801b00da1ef200dc7b304961072007c001034e27fc5b4839507e500363da869a800f0c2c02e84b102920052001c4b309623b2c08240018002006c0068003000e003c0258251024616f43068041009201843068c0500b60d32030c5370e52257c4ae88ef1192152c2d0843309521a143728b1880b71ca43fa87f90e920f8402d8076808314dc6ee825116d21dac03e8041069a301417787b512ba147446540418b7a18341c3806112ba258c065804080c30e1c2de85370c1a12b415c87f9008222fc4828db70c6e18d4209840d0446018404188eb118e102c146404196b22c84020407d8b7a14dc3068b2b11d623c45ac8b57165a241425682b91b6e18dc6b881fd024e197435481f1167d012e007803280832d6429b854b0876059c025804080ef01dc280405b8c763334372809a801f023c00780030002016c0918537003609442de860d001a01f41a68197180a273c4ae84a91709023e02d80490006000402d81230a6e006c12885bd0c1a0c0403e834d180a191c4af895d12c608c447788c9121215342a58d23102e168421e843b015213ac25580cf10ae238203ec0030002016c0918537003609442de860d000e0f3446388eb1206153421e80bf0f26046202dc7c106ca001c001800d0ed6006c000805b00be28dc5d6807c80bf14dc30685bd011e0f9c60286470f7a017c4ae84c7090e23242d0842109d612ac5838522811f16f43068537011e257c4ae896311de232448480a70a9a152c2d0881704e618d421084c304d5023e2de860d0a6e12b45b182b90fea023c20580eb09ea080203ec01b000e047c55d405b94622eb408b40599dd20472003c00300360004003843100b22da41288123034e377430685bd1d9a14dc1768825067607644ae80db03a623242d08817084e02bc0c580a310ba03ca02cc861000f001c001800d003600041808bad0696016c1288123072a069c11e860d0b7a3b3429b895f12ba258c45488c91212168421e84a91bf21d6c21c83990302016202dc00d000e2eb418b400780060034394801b0002) (ReplayFast.packedGroup 6 0xc2c21a84d7013501462b780b70579011e02b86e501ce011c5d180850145004e2b780b7017a014402f82bc801f003c031801280e300e40cc403f80fa012c04d877d0746001c137803e807b037c06c807304de0682017c02f00010056040801500e2017c051401581aa3dec0704011802200f418b40118022005400f8089012a00f63da80118f7a0054008878f01ba026401e4069875601a205cce970171000e462800281cf2ecc00140e585c6000a071cfe700050006000800281c30ca400140df82da000a06ec6390005036607a800281af0bac00140d58426000a069cae500050226044800281a303a400140cf9942000a063c4610005031606c8002817f060c00140bd8202000a05dcb0f000502e606a8002816f193c00140438086000a058c91f000502b61b98002815718cc00140a98ae6000a052c1d50005028e49d800281430d44001409d9fc2000a04dce930005023e74a8002811724b4001403380660bfa042c0e500050206071800280f700cc0f940698066033a031c3c9000501861e5800280bf08240014057840e000a014c1f90005007e1bb8002803702bc0258c830102047418587050869005600f801500521ef400d87b5062d00be001857b01c63f841828459132500a6001837700c50076001801d0dc618e40c18233005218ec03a8633087201cc09d83968053000c3938c83030627ea007c4f9001d007e0018029002a18e418b801d800618ec1b640138096004c007c0030096003a009c0130745005600a83170f7a1ed458b4015802a1ef402b801e802b00540018069033a26aa00ac01d002a00ba00ec061002b005400e87bd00f6266c04287b315461dac02f87c0810b1a9c3f9401d8f6a1edc04287bc802b005404d801d011e1f0200ec7b51802028a00ac029002a000c0ea804b09f2003e062800f02c60072043c48b0965005600a8087005d007e00f87c0810f0054030c7bd00af1ed439f4015802a1bc405780030052012c03080290096015c1d1877d073e2e04202843503461c1411d8703014a149a03dc00301be408a030c277050e3a4c3958552802b1bc411480af0052012c02b839f07c20ff400a84390a4a11d43cc8435018a1c4430584ae80af000c01483a71d2614ac014804b0e56058c06b8799086a16ec3a4860b063501461d88002805f0f643e0402980521f04017805680531f040178381005201ec02880610f7900a63e0807b005e00a402bc7b5070101461b28a3c8053022c1b28028805f000c3e0834101520e6c028802f117224d405b81791c3a015c22d841e80af000c3e080a90736015c017405180061f04054839b068200bc10388b900ae24d4063874301ca014404380a1013900be3e080a9073601ec3da8367005d02a600187c1068202a404487c1015601ec3de834f06b902ae3da80a9800601ec05486390f1e1ef2054c07b01d90266356883080c301844184069800615cc5cc806880f71f0404c807b0f661592052c74d000502663da807b80061f0403d8381175a26aa048c2150005023e1a780a881170d94047407b8f8201ec3db8f9a81031c1c38481d702c611d44a28ff080f7000c3db87bd00f60212027c367009e288203dc935117202dc0bc835280ef0d2400140758dc627ba01dc0030ade3f9c6b580d30ab5008e2e685cb004200ec011406d80060fdc38381630e1201b403980cb04da02e4192406d87ee04f4248810680d3000c29786d70b1e0ddc02687d71e760694238806901aa0482034c7611f860052033c4570fde000c6508f7a80cb2ddc001401985ea342419680f10031018e7f5800280c3000c35186b50d5a02c451e405d87ca3ae202dc48b0c5e3e646558b7f0e921d5c1fb87090e0e0a040b18475030200547d7826909f202940394053975a000a020c45900e21cc405a800314e21a2c1038102807b0aec51e401b80362a243658a3a80770bf404840338602000e019841d0f66000a011c5cb0b9a0084124803a8007000c02080a716d237741c2814105b21d2c02981a7072a008c01e87f71dbe02fc2a288270b76048c2b4811880a71584020c2a7179e000c2658a52807722144d4402789160e3a009c26f09f1003e013848f0029000e001800f0839000e21b8002801f0a9c001c0670f66000c009800f0f82377420e82d916d2029c01d81230a6e008c03d403b96d2029c2b787b7034e00ec150823d0be217d41a940058f6e0e62001c7c104f21f0420e80030026003c393804b091612c42dd847d090a13e4293826f0e9210e408e83a5074e0f841fe8edf06a602ea001c003002618bc3e08ddd05b2048c1a680a7000a257445f83b505de2da403b829907ce315c0c3841716fe1d5c03240038026003c3e08003014e0e146ee862f069a0f9c00288bf12ba39cc0c38c57055a102200dc6b50d6628ba001c00300360442001c47900ea1edc2b78d6b0916000c02084b300a60c14765874700da15b2001c4790f6e15bc245800280a72e8c0b98790808311e42b7848b06aa000a009c7c11bba2da4053800f00261ed40d3839505da0e440f18d528027004c3e080088027003c3e080a716d2377416c8013047a0b5c01dc2190485004e12880af00820d3400987270bf200ec0884013815e004a020c0a7000a257402d403f894201ca01dc6e50e4e0204343804118fa136c22c8205087201cc200803e8027)) (q (ReplayFast.packedGroup 6 0x340028011036e147c38c871b00aa069c16c83950e961fdc4af896312ca235c484882d091a2d2c0c885150336175c0124003801a115c3888003019e031c20e4007800200340604005800200340a04001801a09e4006841d002200340208009000e001409185c70a6e000400582d90e4e014c64187b7047a08d40d38395069602ac10c800f029a1adc00987070e9210e410687f703021e9c17c895f183e14d2009c00d00220b6411e814d0d6e069c10c834b02463b2c829868b03c6004c08c82a5008a090443e887b015a2c247804013856215ec2b680fb04161092007c00b00021c9c3db805300121b8c297863b00ea02fc00e809b00e60a940624009801a0024002c00d083a003416c80010016011c11e872718b2053435b8007005e1edc0d38233054a02ac0098251001e183408687490f4e012a000c00d0022001c005834d0002048c2e3888100a6254411e88a9000a1072000c00d069a000462b895f11521074006800b00a6001411e4001801a1074006800b00a608f43a4834d000e00042b78051016e017c3db80cb01410006008800d04a2000430690330231001e00680070839003e057828a800f002c0038011001a0d341f383af00160b6439380530f6e08f40d3834b05be0e6410c808d0419002e006841d001a00440208019070e0b64024865d00520464007802b047a1aac832821706c6008c09185370b8e020c018800b07d6086401b802d004201fc14a80f10661002e02080110cba1aac29b85c70062020c1b1821720ca00e401b802d004200d403f886311b60a5430b895f12ba21ac4648817080602cc019800b095500e6020801120ca19741f7825900fe01ac4a88957005a234c4778c1f10d60f0c0d880c902d2318c059815d006500c647e875512be257460f88c900f21a5a011c00d00920b64015823d004600643db81a71da61d2413380308057003400780230052006416c802b014a00c2015c00d0022010408c80490cba048c29b85c70f6e069c1cd83950056185c30a803700721d5c66287f70e3e1c744af8265006900e600880410b8e00dc29b806b00fe025c0218f5c806f07dc008402b8022171c29b8bbb1832257c4ae871f11de21ac4a684ed05ee3b0c0158c8a806315bc7bd80b70ab62e6403984d51d2e00f2007c00f004700340088029023209440db80230b8218343db8a07034d00a6006801100320b640248029006208f43559065042e00dc09180390f6e069c76987490eaa004402085c70a6e1974041803f0c2e01ac03f802d1d86010e1328950807f00445dd84d912b900e6014800f801e006201bc08101c63f242f88063016201640514031801a00a400c82d9047202443db81a7001e00c430b8615006e00340088123009219740a684070d520614035807f10e600e48308f5c80730104008871f012e3b0c1e189510992244417b807b167d00de00f80910af614bc37887d7009a02a4253804308de2e641ed80b9024900c60208011001a048c3db81a702161dac0a28bba8053003400c802300120204071809d00ee138404d80db058a028a011c00d003200fc0044019801a10740068011003208f4011811906c6012416c8217006218bc1a683e7075e1edc0d3839905ce229c454894d116623044af8881192601742ce84088047003400c80310c5e0d34024810b0ac2004400682d9047a085c1f383af034e0d2c1cc8ed3114e22a43aa88b31182024c6494019801a10740068011004601541cd81a7069a0b640248019023200a4018862f07ce0ebc2458037007205343548185009e16ec066867f0eaa06b4140404f801a004424581a7069a0f9c1d782d9096204ac5b58c930e2222cc4ae805a8073003429780390de2013a02ac00d0ac1013e2dd84f9019a1cb41728c0a805300440068123069a0ebc32e84c90b8e14dc74482fd05f6033479889510eaa1d5c30b88ef12de0152011c00d083a00340088019024600c4317834d075e0b64024865d0f6e15ec0d382df0992122c011814d0d52061401b80290b760334440875512960a04458818f192500a6006801109161edc0d3857b069a123c04384b11d9608ec095856d084a2dac07d80290e2210e40364037801a00440d3834d075e32ac798895d0b7622cc27240238a5e1bc43eb804d094e10ac1ed853109650066006841d001a01040088037069a00c4048811907ce0ebc16c80490cba15bc05b8b990f6e069c16f839b0046053435481850032088430b861500fe025c2e681b10cfd0066006804105b2012435481a7069a0f9c32e8cab0586319c4af853f0a7a22a400c4023801a010400882df034e0d341f383af0a5e1bc405a827b05ca1e743a480cd1f3208344ae821d11662dec011403780620244006841d08f215bc0384031801a0104008834d07ce0ebc16c80490cba09440048031047a1aac8328217006e04647169033036e0d8c46088bf0cfe24444a68b1504ad00de006834d083a0034008823d0f6e038c1cc85bb006d00c600682510092013c2b0800d0022010408c834d07ce069c16f839b1e42378c01888c1117a134438f85d711522d5c01682e106d5013e00680770839012e44b87f4808300345b44011814e0036008800d00821ef4351801101ae1f02020c7c10f7a0044027402781360184020401b804e018c1378bbf0d89001e3938c8300a6012c007801b000e) (q (ReplayFast.packedGroup 4 0x307c64f871b0e3225744a68ec3004204a44b2882d11de001c38880570d16414c219870719f213a4287801302320e6c363809e8027002c0019053000e015c00f84b3000a003416c874b0b76138404780cc8017002c007c00d000a0b6402a81a7047a08641a58503072a1d2c199829b0fed002e00380650e2200260028011001a001c001812300aa0b641ca874b198a3cfc2e885c7069a094400d811080070044000800d000a001c02a81a705b2000c004823d06c2140c1a582db0432002c0a68103017602fc037808500c2028c06a81e304a208fc441877880170004008800d00aa00241b08007046602ac22b80cf018e0442004c005000200440068003000e0024005805505b20e543a587f712ba253420e803b0b761f7a005c00d029a0944006800505b21abc02a83950e9609743fb40098dd6115c0694003801a0044000800700aa1c4400483610006019c00a802702060a9405d84db0189000e0028001001a08f416d805506960b642818007034e0e543a58003002e24ac0f640098e22001c02b80d100ca1a2c0048011000200340208005000e11640a687190e3601540d382d9072a1d2c3fb895f12ba307c459841d007611e42ac80e501460e9c1a683fb1925002600680070e22015c345843301161a8c032814d00aa03441cd811904a2) (ReplayFast.packedGroup 2 0x4006827880030024007800d000a010400880070e22015c34584330e321c6c16c800b029a1abc001812300aa069c1ca874b0fee257c4ae88ef183e25344648c9f1d86008401a88db0252214400085c7018601a42a840018002003400280410022000c09182d90e96002c0a686af00aa069c1ca87f712be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466517 : (runProg 6 (evenMask 217) (s2466517,get4 s2466517 0) p2466517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h43 h44 h58 h59 h61 h63 h64 h117 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466517 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3301,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z4003,Z880,Z880⟩,(R (R Z1583 u96 96) u127 127),Z2377⟩,⟨⟨(R u71 Z301 71),Z3512,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4088,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1798,Z2583⟩,⟨⟨Z513,Z3757,Z513,Z513⟩,Z1269,(R u71 Z1993 71),(R u117 Z2730 117)⟩,⟨⟨Z686,Z3916,Z686,Z686⟩,(R Z1423 u96 96),Z2260,Z2889⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3327,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z4026,Z919,Z919⟩,(R u1 Z1647 1),Z2413⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4123 u43 43),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1848,(R Z2643 u113 113)⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,(R (R Z1318 u89 89) u122 122),Z2033,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R Z2297 u61 61),Z2910⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z4046,Z975,Z975⟩,Z1707,Z2466⟩,⟨⟨Z424,Z3616,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1905,Z2662⟩,⟨⟨Z613,Z3841,Z613,Z613⟩,Z1375,(R Z2086 u43 43),Z2794⟩,⟨⟨(R Z789 u96 96),Z3961,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1496 32),Z2332,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3434,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,(R Z4067 u43 43),Z1004,Z1004⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨Z460,Z3670,Z460,Z460⟩,Z1193,(R u70 Z1949 70),Z2684⟩,⟨⟨(R u6 Z648 6),Z3884,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,(R (R Z2167 u105 105) u122 122),Z2838⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3981,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,Z2357,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3312 u96 96) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z4009,Z889,Z889⟩,(R u32 Z1589 32),Z2381⟩,⟨⟨(R u71 Z309 71),Z3521,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4107,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1820 u44 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z526,Z3762,Z526,Z526⟩,Z1277,(R u71 Z2000 71),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z695 7),(R Z3920 u43 43),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1449,Z2264,Z2893⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3335,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z929,Z4032,Z929,Z929⟩,Z1661,(R Z2432 u127 127)⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),(R Z4128 u43 43),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2650⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,Z1333,Z2048,(R u117 Z2781 117)⟩,⟨⟨Z735,Z3945,Z735,Z735⟩,(R u32 Z1482 32),Z2304,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,⟨Z985,Z4052,Z985,Z985⟩,Z1721,Z2471⟩,⟨⟨Z434,Z3621,Z434,Z434⟩,⟨(R u71 Z1153 71),Z4150,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨Z622,Z3868,Z622,Z622⟩,Z1379,Z2135,Z2806⟩,⟨⟨(R u1 Z795 1),Z3965,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,Z2336,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u117 Z1034 117),Z4071,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1752,Z2547⟩,⟨⟨Z469,Z3703,Z469,Z469⟩,(R Z1213 u96 96),Z1958,Z2688⟩,⟨⟨Z656,Z3901,Z656,Z656⟩,Z1395,(R u123 Z2202 123),(R Z2857 u127 127)⟩,⟨⟨Z854,Z3985,Z854,Z854⟩,(R u32 Z1539 32),Z2361,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4015,Z897,Z897⟩,(R u32 Z1599 32),(R u63 Z2390 63)⟩,⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),(R Z4113 u43 43),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2598⟩,⟨⟨(R Z553 u44 44),Z3778,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1293 u58 58),Z2005,Z2753⟩,⟨⟨(R u7 Z704 7),Z3925,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1453 u61 61),Z2268,Z2899⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3351,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4037,Z947,Z947⟩,(R (R Z1687 u105 105) u113 113),Z2437⟩,⟨⟨(R u1 Z383 1),Z3589,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4133,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u117 Z1881 117),Z2654⟩,⟨⟨Z596,Z3829,Z596,Z596⟩,(R Z1347 u59 59),Z2059,(R u117 Z2785 117)⟩,⟨⟨(R u32 Z751 32),Z3950,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1486,(R (R Z2323 u105 105) u125 125),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨Z189,Z3415,Z189,Z189⟩,⟨Z994,Z4056,Z994,Z994⟩,Z1727,Z2482⟩,⟨⟨Z443,Z3644,Z443,Z443⟩,⟨Z1163,Z4156,Z1163,Z1163⟩,(R u6 Z1925 6),Z2676⟩,⟨⟨(R Z630 u69 69),Z3876,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1383,(R Z2142 u58 58),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z806 1),Z3971,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2341,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,Z1775,Z2560⟩,⟨⟨Z480,Z3712,Z480,Z480⟩,(R u57 Z1225 57),(R u7 Z1971 7),Z2692⟩,⟨⟨(R u70 Z668 70),Z3905,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,Z2251,(R Z2880 u64 64)⟩,⟨⟨Z863,Z3992,Z863,Z863⟩,(R u63 Z1547 63),Z2366,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z4021,Z907,Z907⟩,(R (R u32 Z1611 32) u64 64),(R Z2404 u43 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1097 70),Z4117,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1842,(R Z2616 u59 59)⟩,⟨⟨Z567,Z3786,Z567,Z567⟩,Z1307,Z2022,Z2767⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2276,Z2906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4041,Z951,Z951⟩,Z1699,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3596,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4138,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u117 Z1890 117),Z2658⟩,⟨⟨Z607,Z3835,Z607,Z607⟩,(R u123 Z1357 123),(R u57 Z2072 57),Z2790⟩,⟨⟨Z761,Z3957,Z761,Z761⟩,Z1491,(R (R Z2328 u105 105) u125 125),(R (R u123 Z3050 123) u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z4061,Z1000,Z1000⟩,Z1736,Z2486⟩,⟨⟨Z453,Z3656,Z453,Z453⟩,(R u32 Z1178 32),(R u70 Z1941 70),Z2680⟩,⟨⟨(R u6 Z638 6),Z3880,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1387 32),Z2161,(R Z2829 u53 53)⟩,⟨⟨Z814,Z3975,Z814,Z814⟩,(R Z1529 u96 96),Z2346,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3505,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,(R Z2566 u58 58)⟩,⟨⟨Z504,Z3735,Z504,Z504⟩,(R u57 Z1232 57),(R u7 Z1977 7),Z2697⟩,⟨⟨(R u70 Z676 70),Z3909,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2255,(R Z2885 u64 64)⟩,⟨⟨Z873,Z3997,Z873,Z873⟩,(R u63 Z1553 63),Z2371,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3302,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,Z4004,Z882,Z882⟩,(R (R Z1584 u96 96) u127 127),Z2378⟩,⟨⟨(R u71 Z302 71),Z3515,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),(R Z4103 u43 43),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1799,Z2586⟩,⟨⟨Z516,Z3758,Z516,Z516⟩,Z1271,(R u71 Z1994 71),(R u117 Z2736 117)⟩,⟨⟨(R u7 Z688 7),Z3917,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1424 u96 96),Z2261,Z2890⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z925,Z4028,Z925,Z925⟩,(R u1 Z1653 1),Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,(R Z4124 u43 43),Z1105,Z1105⟩,Z1849,Z2647⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,(R (R Z1319 u89 89) u122 122),Z2034,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3939,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),(R Z2299 u61 61),Z2911⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z4048,Z976,Z976⟩,Z1710,Z2467⟩,⟨⟨Z425,Z3617,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1909 6),Z2663⟩,⟨⟨Z616,Z3854,Z616,Z616⟩,(R u32 Z1376 32),Z2117,Z2796⟩,⟨⟨(R Z790 u96 96),Z3962,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1497 32),Z2333,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4068,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1745,(R u57 Z2502 57)⟩,⟨⟨Z463,Z3689,Z463,Z463⟩,Z1196,(R u70 Z1950 70),Z2685⟩,⟨⟨(R u6 Z650 6),Z3885,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1392 32),(R (R Z2168 u105 105) u122 122),Z2839⟩,⟨⟨Z845,Z3982,Z845,Z845⟩,(R u32 Z1535 32),Z2358,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3313 u96 96) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z4010,Z892,Z892⟩,(R u32 Z1593 32),Z2382⟩,⟨⟨(R u71 Z310 71),Z3522,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z4109,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1823 u44 44),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z527,Z3763,Z527,Z527⟩,Z1286,(R u71 Z2002 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3922,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1450 u61 61),Z2265,Z2894⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3337,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z4033,Z931,Z931⟩,(R u65 Z1670 65),(R Z2433 u127 127)⟩,⟨⟨(R u1 Z376 1),Z3577,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),(R Z4129 u43 43),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1875 u5 5) u53 53),Z2651⟩,⟨⟨Z580,Z3826,Z580,Z580⟩,(R Z1344 u59 59),Z2049,(R u117 Z2782 117)⟩,⟨⟨Z739,Z3946,Z739,Z739⟩,(R u32 Z1483 32),Z2306,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z164,Z3390,Z164,Z164⟩,⟨Z988,(R Z4053 u43 43),Z988,Z988⟩,Z1722,Z2472⟩,⟨⟨Z437,Z3623,Z437,Z437⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),Z2667⟩,⟨⟨Z625,Z3873,Z625,Z625⟩,(R u32 Z1380 32),(R (R Z2138 u44 44) u58 58),(R u63 Z2811 63)⟩,⟨⟨(R u1 Z798 1),Z3966,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2337,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3458,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4073,Z1035,Z1035⟩,(R Z1768 u43 43),Z2548⟩,⟨⟨Z472,Z3707,Z472,Z472⟩,(R Z1214 u96 96),(R u7 Z1962 7),Z2689⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R u123 Z2215 123),Z2859⟩,⟨⟨Z856,Z3986,Z856,Z856⟩,(R u63 (R u32 Z1541 32) 63),Z2362,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4016,Z898,Z898⟩,(R u32 Z1601 32),(R u63 Z2392 63)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3547,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,Z2601⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,(R Z1294 u58 58),Z2011,Z2764⟩,⟨⟨(R u7 Z706 7),Z3926,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1454 u61 61),Z2269,Z2902⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3352,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z948,(R Z4038 u43 43),Z948,Z948⟩,Z1693,Z2444⟩,⟨⟨(R u1 Z385 1),Z3591,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),Z4134,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,Z2655⟩,⟨⟨Z599,Z3830,Z599,Z599⟩,(R Z1348 u59 59),Z2060,(R u117 Z2786 117)⟩,⟨⟨Z752,Z3951,Z752,Z752⟩,Z1487,(R (R Z2325 u105 105) u125 125),(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨Z190,Z3417,Z190,Z190⟩,⟨Z995,Z4057,Z995,Z995⟩,Z1730,Z2483⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,⟨(R u32 Z1168 32),Z4162,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1935 70),Z2677⟩,⟨⟨(R Z631 u69 69),Z3877,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1384,(R (R Z2143 u44 44) u58 58),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z808 1),Z3972,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1525,Z2342,Z3095⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u117 Z1043 117),Z4079,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1777,(R Z2562 u58 58)⟩,⟨⟨(R Z496 u43 43),Z3713,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1226 57),(R u7 Z1973 7),Z2693⟩,⟨⟨(R u70 Z670 70),Z3906,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,Z2252,(R Z2881 u64 64)⟩,⟨⟨Z866,Z3993,Z866,Z866⟩,(R u63 Z1549 63),Z2367,(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3323,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R Z4022 u43 43),Z911,Z911⟩,(R (R u32 Z1612 32) u64 64),Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1099 70),Z4119,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1843,(R Z2618 u59 59)⟩,⟨⟨Z569,Z3787,Z569,Z569⟩,Z1309,Z2023,Z2768⟩,⟨⟨(R u71 Z721 71),Z3932,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2280,Z2907⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4042,Z952,Z952⟩,Z1701,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3613,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4140,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u117 Z1892 117),Z2659⟩,⟨⟨Z609,Z3837,Z609,Z609⟩,(R u123 Z1366 123),(R u57 Z2074 57),Z2791⟩,⟨⟨Z772,Z3958,Z772,Z772⟩,(R u32 Z1492 32),Z2329,Z3052⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3425,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1001,Z4063,Z1001,Z1001⟩,Z1741,Z2487⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,(R u32 Z1181 32),(R u70 Z1944 70),Z2681⟩,⟨⟨(R u6 Z641 6),Z3881,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1388 32),(R (R Z2164 u105 105) u122 122),(R u117 Z2833 117)⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1530 u96 96),Z2348,Z3158⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3508,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4084,Z1057,Z1057⟩,Z1794,(R Z2567 u58 58)⟩,⟨⟨Z507,Z3739,Z507,Z507⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2698⟩,⟨⟨(R u70 Z677 70),Z3910,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2256,Z2886⟩,⟨⟨Z875,Z3999,Z875,Z875⟩,Z1571,Z2372,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3304,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z884,Z4007,Z884,Z884⟩,(R (R Z1585 u96 96) u127 127),Z2379⟩,⟨⟨(R u71 Z303 71),Z3517,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4105,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z521,Z3759,Z521,Z521⟩,Z1274,(R u71 Z1997 71),(R u117 Z2742 117)⟩,⟨⟨(R u7 Z691 7),Z3918,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u96 96),Z2262,Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3331,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z926,Z4029,Z926,Z926⟩,(R u1 Z1655 1),Z2419⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨Z1110,(R Z4125 u43 43),Z1110,Z1110⟩,Z1850,Z2648⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,(R (R Z1320 u89 89) u122 122),Z2043,(R Z2778 u53 53)⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),(R Z2300 u61 61),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨Z977,Z4049,Z977,Z977⟩,Z1715,Z2469⟩,⟨⟨Z431,Z3619,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4147,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),Z2664⟩,⟨⟨Z618,Z3861,Z618,Z618⟩,Z1377,Z2124,Z2797⟩,⟨⟨(R Z791 u96 96),Z3963,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1499,Z2334,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4069,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨Z466,Z3690,Z466,Z466⟩,Z1202,(R u70 Z1951 70),Z2686⟩,⟨⟨(R u6 Z651 6),Z3886,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1393 32),(R Z2169 u122 122),(R u117 Z2844 117)⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,(R u32 Z1537 32),Z2359,Z3198⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3314 u96 96) u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4011,Z894,Z894⟩,(R u32 Z1595 32),(R u63 Z2385 63)⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1825 u44 44),(R Z2593 u122 122)⟩,⟨⟨Z528,Z3775,Z528,Z528⟩,(R Z1291 u58 58),(R u71 Z2003 71),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3923,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1451 u61 61),Z2266,Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3339,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z4034,Z937,Z937⟩,(R u65 Z1673 65),(R Z2434 u127 127)⟩,⟨⟨(R u1 Z377 1),Z3578,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),(R Z4130 u43 43),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1876 u5 5) u53 53),Z2652⟩,⟨⟨Z584,Z3827,Z584,Z584⟩,(R Z1345 u59 59),Z2051,(R u117 Z2783 117)⟩,⟨⟨(R u32 Z745 32),Z3948,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1484 32),Z2311,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨Z187,Z3412,Z187,Z187⟩,⟨Z989,Z4054,Z989,Z989⟩,Z1724,Z2476⟩,⟨⟨Z440,Z3633,Z440,Z440⟩,⟨(R u71 Z1156 71),Z4154,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),Z2674⟩,⟨⟨(R Z627 u69 69),Z3874,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1381 32),(R (R Z2140 u44 44) u58 58),Z2812⟩,⟨⟨(R u1 Z802 1),Z3967,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2339,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1037 117),Z4074,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1773,Z2553⟩,⟨⟨Z473,Z3708,Z473,Z473⟩,(R u57 Z1220 57),(R u7 Z1967 7),Z2690⟩,⟨⟨(R u70 Z664 70),Z3903,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R Z2218 u105 105),Z2865⟩,⟨⟨Z858,Z3987,Z858,Z858⟩,(R u63 (R u32 Z1543 32) 63),Z2363,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4017,Z902,Z902⟩,(R (R u32 Z1609 32) u64 64),(R u63 Z2396 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4115,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1839,Z2607⟩,⟨⟨Z561,Z3783,Z561,Z561⟩,(R Z1295 u58 58),Z2016,Z2765⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2274,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z4039,Z949,Z949⟩,Z1694,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3593,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4136,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u117 Z1884 117),Z2656⟩,⟨⟨(R Z601 u5 5),Z3832,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1354,Z2061,(R u117 Z2787 117)⟩,⟨⟨(R u32 Z755 32),Z3952,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1488,(R Z2326 u125 125),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3418,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z4059,Z998,Z998⟩,Z1731,Z2484⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨(R u32 Z1172 32),Z4163,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1938 70),Z2678⟩,⟨⟨Z633,Z3878,Z633,Z633⟩,Z1385,Z2154,(R u63 Z2823 63)⟩,⟨⟨(R u1 Z809 1),Z3973,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1526,Z2343,Z3096⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u117 Z1045 117),(R Z4080 u43 43),(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1778,(R Z2563 u58 58)⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,(R u57 Z1229 57),(R u7 Z1974 7),Z2694⟩,⟨⟨(R u70 Z673 70),Z3907,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,Z2253,(R Z2883 u64 64)⟩,⟨⟨Z868,(R Z3995 u43 43),Z868,Z868⟩,(R u63 Z1550 63),Z2368,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3324,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4023,Z913,Z913⟩,(R (R u32 Z1613 32) u64 64),Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4120,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,(R u123 Z2625 123)⟩,⟨⟨Z570,Z3789,Z570,Z570⟩,Z1312,Z2025,Z2770⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),Z2283,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z4044,Z964,Z964⟩,Z1704,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3614,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u117 Z1895 117),Z2660⟩,⟨⟨Z610,Z3839,Z610,Z610⟩,(R u123 Z1367 123),(R u57 Z2081 57),Z2792⟩,⟨⟨Z778,(R Z3959 u43 43),Z778,Z778⟩,(R u32 Z1493 32),Z2330,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,Z1742,(R u57 Z2490 57)⟩,⟨⟨Z457,Z3665,Z457,Z457⟩,Z1186,(R u70 Z1946 70),Z2682⟩,⟨⟨(R u6 Z642 6),Z3882,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,(R Z2165 u105 105),(R u117 Z2835 117)⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1531 u96 96),Z2351,Z3178⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3509,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1795,Z2579⟩,⟨⟨Z510,Z3746,Z510,Z510⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2699⟩,⟨⟨(R u70 Z679 70),Z3911,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2257,Z2887⟩,⟨⟨Z876,Z4001,Z876,Z876⟩,Z1572,Z2374,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3307,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z4008,Z886,Z886⟩,(R Z1586 u127 127),Z2380⟩,⟨⟨(R u71 Z308 71),Z3519,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1811,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z525,Z3760,Z525,Z525⟩,Z1275,(R u71 Z1999 71),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),(R Z3919 u43 43),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2263,Z2892⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3333,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,Z4030,Z928,Z928⟩,(R u1 Z1659 1),Z2421⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),(R Z4126 u43 43),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1851,Z2649⟩,⟨⟨Z578,Z3824,Z578,Z578⟩,(R Z1321 u122 122),Z2045,(R u117 Z2780 117)⟩,⟨⟨(R u71 Z732 71),Z3944,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,(R Z2301 u61 61),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,⟨Z980,Z4051,Z980,Z980⟩,Z1716,Z2470⟩,⟨⟨Z433,Z3620,Z433,Z433⟩,⟨(R u71 Z1152 71),Z4149,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2665⟩,⟨⟨Z619,Z3866,Z619,Z619⟩,Z1378,Z2126,Z2805⟩,⟨⟨Z792,Z3964,Z792,Z792⟩,Z1500,Z2335,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4070,Z1032,Z1032⟩,Z1749,Z2541⟩,⟨⟨Z468,Z3696,Z468,Z468⟩,(R Z1210 u96 96),Z1952,Z2687⟩,⟨⟨(R u6 Z653 6),Z3897,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1394 32),Z2201,(R u117 Z2845 117)⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,(R u63 (R u32 Z1538 32) 63),Z2360,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3315 u96 96) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z896,Z4012,Z896,Z896⟩,(R u32 Z1598 32),Z2386⟩,⟨⟨(R u71 Z312 71),Z3545,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1826,Z2594⟩,⟨⟨(R Z550 u44 44),Z3776,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1292 u58 58),(R u71 Z2004 71),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3924,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1452 u61 61),Z2267,Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3341,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z4036,Z939,Z939⟩,(R u65 Z1679 65),Z2435⟩,⟨⟨(R u1 Z379 1),Z3579,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4132,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,Z2653⟩,⟨⟨Z590,Z3828,Z590,Z590⟩,(R Z1346 u59 59),Z2054,(R u117 Z2784 117)⟩,⟨⟨(R u32 Z749 32),Z3949,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1485 32),Z2317,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨Z188,Z3413,Z188,Z188⟩,⟨Z990,Z4055,Z990,Z990⟩,Z1725,Z2481⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨(R Z628 u69 69),Z3875,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1382 32),(R (R Z2141 u44 44) u58 58),Z2813⟩,⟨⟨(R u1 Z804 1),Z3968,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2340,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3481,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u117 Z1039 117),Z4075,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1774,Z2554⟩,⟨⟨Z474,Z3710,Z474,Z474⟩,(R u57 Z1223 57),(R u7 Z1968 7),Z2691⟩,⟨⟨(R u70 Z667 70),Z3904,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,Z2250,Z2875⟩,⟨⟨Z860,Z3988,Z860,Z860⟩,(R u63 (R u32 Z1544 32) 63),Z2365,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4020,Z905,Z905⟩,(R (R u32 Z1610 32) u64 64),(R u63 Z2398 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3557,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1095 70),Z4116,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1841,(R Z2615 u59 59)⟩,⟨⟨Z564,Z3784,Z564,Z564⟩,Z1306,Z2019,Z2766⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2275,Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z4040,Z950,Z950⟩,Z1695,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3595,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4137,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u117 Z1886 117),Z2657⟩,⟨⟨(R Z602 u5 5),Z3833,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u123 Z1355 123),(R u57 Z2070 57),(R u117 Z2788 117)⟩,⟨⟨(R u32 Z758 32),Z3956,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1490,(R (R Z2327 u105 105) u125 125),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3420,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z4060,Z999,Z999⟩,Z1733,Z2485⟩,⟨⟨Z451,Z3654,Z451,Z451⟩,⟨(R u32 Z1174 32),Z4165,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1940 70),Z2679⟩,⟨⟨(R u6 Z635 6),Z3879,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1386 32),Z2158,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z811 1),Z3974,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1528 u96 96),Z2345,Z3097⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3501,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u117 Z1048 117),Z4082,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1780,(R Z2565 u58 58)⟩,⟨⟨Z503,Z3733,Z503,Z503⟩,(R u57 Z1231 57),(R u7 Z1976 7),Z2695⟩,⟨⟨(R u70 Z674 70),Z3908,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2254,(R Z2884 u64 64)⟩,⟨⟨Z872,(R Z3996 u43 43),Z872,Z872⟩,(R u63 Z1552 63),Z2369,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3325,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z4025,Z916,Z916⟩,(R u1 Z1644 1),Z2412⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4121,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,(R u123 Z2637 123)⟩,⟨⟨Z574,Z3810,Z574,Z574⟩,(R (R Z1317 u89 89) u122 122),Z2028,Z2771⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),Z2289,Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z4045,Z973,Z973⟩,Z1705,Z2464⟩,⟨⟨Z421,Z3615,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4143,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1900 u69 69),Z2661⟩,⟨⟨Z612,Z3840,Z612,Z612⟩,(R Z1369 u89 89),(R u57 Z2083 57),Z2793⟩,⟨⟨(R Z786 u96 96),(R Z3960 u43 43),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1494 32),Z2331,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3433,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4066,Z1003,Z1003⟩,Z1743,(R u57 Z2496 57)⟩,⟨⟨Z459,Z3666,Z459,Z459⟩,Z1190,(R u70 Z1947 70),Z2683⟩,⟨⟨(R u6 Z644 6),Z3883,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R (R Z2166 u105 105) u122 122),(R u117 Z2836 117)⟩,⟨⟨(R u65 Z830 65),Z3980,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),Z2356,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3510,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1797,Z2580⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,Z1237,(R u71 Z1991 71),(R u117 Z2729 117)⟩,⟨⟨Z682,Z3912,Z682,Z682⟩,(R Z1422 u96 96),Z2258,Z2888⟩,⟨⟨Z878,Z4002,Z878,Z878⟩,(R (R Z1582 u96 96) u127 127),Z2376,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466517 ok2466517)
