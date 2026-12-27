import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 32989308665882) (lf 522473088689405988) (lf 16644104312)) (node (lf 1319057) (lf 396360752573218824) (lf 132507057823949) (lf 126457259802696)) (node (lf 6241624093) (lf 14832672917) (lf 140754200363192) (lf 6241624093)) (node (lf 102816082665643) (lf 15101305051) (lf 3277149) (lf 102816082665643))) (node (node (lf 1122437) (lf 8389107741) (lf 1071984270166769830) (lf 15301640209)) (node (lf 10537312403) (lf 6241755211) (lf 7449960551) (lf 128657491050586)) (node (lf 12819095703) (lf 1777753) (lf 68726725247036) (lf 12819095703)) (node (lf 129754184655018) (lf 6510338127) (lf 10201636888) (lf 129754184655018))) (node (node (lf 9887797121271134814212) (lf 111063963566275) (lf 61030211084363) (lf 123155503644696)) (node (lf 118208171548823) (lf 7449747535) (lf 62129655382064) (lf 131956831289446)) (node (lf 2886000675) (lf 136904298930391) (lf 3195139) (lf 2886000675)) (node (lf 7583703085) (lf 53332555800657) (lf 15436128358) (lf 7583703085))) (node (node (lf 1302673) (lf 56630687899719) (lf 68726792478765) (lf 136351522422836)) (node (lf 7969714099905612644488) (lf 62128917192781) (lf 8121131061) (lf 7969714099905612644488)) (node (lf 6912532515) (lf 423388948615282762) (lf 3178773) (lf 6912532515)) (node (lf 1507509) (lf 9445746397716005191840) (lf 12482723847) (lf 1507509)))) (node (node (node (lf 1204359) (lf 4094124085) (lf 15839592677) (lf 10201735192)) (node (lf 1543675923) (lf 8560262138234951729288) (lf 139104127590605) (lf 138551887888456)) (node (lf 10805813397) (lf 14765555860) (lf 2072795) (lf 10805813397)) (node (lf 129204361715875) (lf 14832853149) (lf 3285391) (lf 129204361715875))) (node (node (lf 73735) (lf 12819218590) (lf 136904835916005) (lf 15704342545)) (node (lf 12147990677) (lf 6241755205) (lf 7449927727) (lf 125359358771296)) (node (lf 2214846489) (lf 66526426882121) (lf 141304224653533) (lf 2214846489)) (node (lf 11745452199) (lf 6376054815) (lf 12483338298) (lf 11745452199))) (node (node (lf 1286277) (lf 13490495683) (lf 495455339820105770) (lf 131951596797976)) (node (lf 1253401) (lf 14966989007) (lf 9445818464107209818288) (lf 136355146301546)) (node (lf 6778298403) (lf 15101272265) (lf 3211529) (lf 6778298403)) (node (lf 131953275011216) (lf 436900847076180000) (lf 16107217008) (lf 131953275011216))) (node (node (lf 1433735) (lf 127007486189767) (lf 68727060930605) (lf 119859250413626)) (node (lf 50031738724379) (lf 132505178595529) (lf 13724936103172250566708) (lf 50031738724379)) (node (lf 126455515504774) (lf 14967087323) (lf 3244315) (lf 126455515504774)) (node (lf 409638) (lf 6913040483) (lf 14630838362) (lf 409638)))) (node (node (node (lf 1597587) (lf 33539064504365) (lf 60480052543558) (lf 12483436602)) (node (lf 10134659219) (lf 58829979623499) (lf 1957999) (lf 126458199326806)) (node (lf 2214846487) (lf 423386749323591702) (lf 1794235) (lf 2214846487)) (node (lf 7315234859) (lf 16980353229) (lf 3187075) (lf 7315234859))) (node (node (lf 1122439) (lf 4026925088) (lf 136905372803301) (lf 16643981329)) (node (lf 1677910035) (lf 14832771277) (lf 131407411994799) (lf 136354475212896)) (node (lf 6509830173) (lf 53332287234073) (lf 141304224686305) (lf 6509830173)) (node (lf 16040452263) (lf 123710025162959) (lf 14362386518) (lf 16040452263))) (node (node (lf 1679533) (lf 15369609413) (lf 62129722712165) (lf 109963242962996)) (node (lf 396334361072549908) (lf 14966972615) (lf 958547) (lf 138555109113976)) (node (lf 55528894341157) (lf 14564270233) (lf 3260685) (lf 55528894341157)) (node (lf 417827) (lf 141302345490653) (lf 16912523388) (lf 417827))) (node (node (lf 1695919) (lf 7896134315035445444742) (lf 132507057873125) (lf 128655343566906)) (node (lf 837756402579759250) (lf 8855446076609906966672) (lf 8121122904) (lf 837756402579759250)) (node (lf 2550431752) (lf 68725987057755) (lf 3162411) (lf 2550431752)) (node (lf 136901614280857) (lf 7181492323) (lf 15301927012) (lf 136901614280857)))) (node (node (node (lf 73733) (lf 4094074925) (lf 495452590436827174) (lf 14362484822)) (node (lf 10182728842672787832836) (lf 12175328513094859710530) (lf 62129856929839) (lf 138552827412566)) (node (lf 10805829783) (lf 122609976533143) (lf 68726792364093) (lf 10805829783)) (node (lf 7315234853) (lf 53332690034775) (lf 1187845) (lf 7315234853))) (node (node (lf 4899151881) (lf 3615931174303144902723) (lf 1080992019110461640) (lf 102264782405656)) (node (lf 47830836371475) (lf 15906611405) (lf 62129789829200) (lf 131956697071716)) (node (lf 725166411895472272) (lf 14564384969) (lf 141304157569248) (lf 725166411895472272)) (node (lf 401455) (lf 1008928926708908190) (lf 15033475168) (lf 401455))) (node (node (lf 647185) (lf 47833655337027) (lf 68726792478821) (lf 125356405981236)) (node (lf 101715094462613) (lf 53331750412361) (lf 679987) (lf 101715094462613)) (node (lf 319523) (lf 136903761928345) (lf 3211535) (lf 319523)) (node (lf 1482805) (lf 141302345474257) (lf 10200743943) (lf 1482805))) (node (node (lf 270353) (lf 44535120453701) (lf 130307900350637) (lf 117661166649416)) (node (lf 6241361947) (lf 6107586627) (lf 141303956185273) (lf 6241361947)) (node (lf 58827831877675) (lf 68725987057741) (lf 3162443) (lf 58827831877675)) (node (lf 1531963) (lf 1876069) (lf 15704580202) (lf 1531963))))) (node (node (node (node (lf 1204357) (lf 32438948806682) (lf 4280131069392286416932) (lf 16912449543)) (node (lf 1450129) (lf 128106595147973) (lf 132507057823917) (lf 128656283091016)) (node (lf 10805813403) (lf 14765719748) (lf 140754200232120) (lf 10805813403)) (node (lf 102815948431523) (lf 139103322218715) (lf 3342685) (lf 102815948431523))) (node (node (lf 1220741) (lf 68723570810909) (lf 127558852591782) (lf 15302008932)) (node (lf 12147925139) (lf 7315497035) (lf 7449960527) (lf 131956025983066)) (node (lf 14966579351) (lf 53332287348809) (lf 17249050861) (lf 14966579351)) (node (lf 3154468903) (lf 6510338079) (lf 12080021509) (lf 3154468903))) (node (node (lf 1286289) (lf 1613893) (lf 61030211084331) (lf 125354526933016)) (node (lf 118208171532435) (lf 5302214727) (lf 141303419363565) (lf 136354877866086)) (node (lf 11476983971) (lf 123709622509721) (lf 3219847) (lf 11476983971)) (node (lf 7583703085) (lf 53332555800609) (lf 15704342533) (lf 7583703085))) (node (node (lf 1433745) (lf 56630687883331) (lf 68727060930661) (lf 138550545711156)) (node (lf 7969822186296669536392) (lf 62128917192777) (lf 8389566565) (lf 7969822186296669536392)) (node (lf 6912598055) (lf 423388948615282714) (lf 3227925) (lf 6912598055)) (node (lf 12349513876) (lf 9445746397716005126304) (lf 12483354682) (lf 12349513876)))) (node (node (node (lf 1335431) (lf 4094124077) (lf 15571132612) (lf 12080021521)) (node (lf 1812111379) (lf 8560262142083443769480) (lf 139104127590573) (lf 119861129461846)) (node (lf 14832378013) (lf 120960776175764) (lf 2072763) (lf 14832378013)) (node (lf 1053937981860438178) (lf 15101305037) (lf 3309941) (lf 1053937981860438178))) (node (node (lf 188423) (lf 491568) (lf 128108608659657) (lf 15704662122)) (node (lf 6641530511650192507012) (lf 7315628109) (lf 132507192090855) (lf 126458870415456)) (node (lf 53328528793625) (lf 48934106505241) (lf 140754468831452) (lf 53328528793625)) (node (lf 12819226795) (lf 123710025195735) (lf 13422362629) (lf 12819226795))) (node (node (lf 1679493) (lf 13758931139) (lf 486447590205374506) (lf 136349643374616)) (node (lf 18143619768341) (lf 13893198023) (lf 9445818464106941382832) (lf 138554169589866)) (node (lf 3557138469) (lf 16711950553) (lf 3178765) (lf 3557138469)) (node (lf 434227) (lf 436900847076114464) (lf 16643981317) (lf 434227))) (node (node (lf 1695879) (lf 127008023060679) (lf 68726792429645) (lf 123157785346106)) (node (lf 50031738740763) (lf 132506252353741) (lf 2039929) (lf 50031738740763)) (node (lf 3288653861) (lf 999920078253801626) (lf 3277083) (lf 3288653861)) (node (lf 409622) (lf 7181475939) (lf 15033171975) (lf 409622)))) (node (node (node (lf 1597603) (lf 68723570860085) (lf 60480052543526) (lf 13422362641)) (node (lf 10403094675) (lf 58829979639883) (lf 62129856929895) (lf 128657222615126)) (node (lf 2080595991) (lf 396364601467912214) (lf 138554170359994) (lf 2080595991)) (node (lf 4094042157) (lf 16980353181) (lf 3219847) (lf 4094042157))) (node (node (lf 1237127) (lf 4765294659) (lf 132506789388489) (lf 16644186232)) (node (lf 2080579607) (lf 15906513101) (lf 1080995317913600174) (lf 138553498501216)) (node (lf 6509830169) (lf 66526963769369) (lf 141303956250849) (lf 6509830169)) (node (lf 16040583343) (lf 123710025162911) (lf 14630469637) (lf 16040583343))) (node (node (lf 918828892453732484) (lf 8412634141899923931268) (lf 68727060930667) (lf 117659824472116)) (node (lf 396330512580509704) (lf 16040714439) (lf 958515) (lf 396330512580509704)) (node (lf 88255274414894044026257412) (lf 16711884953) (lf 3293453) (lf 88255274414894044026257412)) (node (lf 417811) (lf 123710025179345) (lf 1187847) (lf 417811))) (node (node (lf 927837191354318982) (lf 8486430125394151096454) (lf 139104396091627) (lf 131953878499386)) (node (lf 981871590655615122) (lf 6107619411) (lf 8121122904) (lf 981871590655615122)) (node (lf 3221536776) (lf 53332555816989) (lf 3309867) (lf 3221536776)) (node (lf 12416614552) (lf 6913024067) (lf 15435874311) (lf 12416614552)))) (node (node (node (lf 172037) (lf 4094074909) (lf 128108608413863) (lf 14630920282)) (node (lf 10182836931262867980292) (lf 1053955576194228418) (lf 7584211047) (lf 123159932829786)) (node (lf 14966595743) (lf 122060287959238) (lf 68727262249052) (lf 14966595743)) (node (lf 7315365933) (lf 6510338139) (lf 1089553) (lf 7315365933))) (node (node (lf 79791760533807327459983364) (lf 13356277955) (lf 1117024664621465800) (lf 109961363914776)) (node (lf 5838659603) (lf 5436465227) (lf 62129789829168) (lf 136354743648356)) (node (lf 1008894837821505680) (lf 16711885015) (lf 141303889133792) (lf 1008894837821505680)) (node (lf 7583703087) (lf 1008928926440472734) (lf 15301640197) (lf 7583703087))) (node (node (lf 385055) (lf 56629748359235) (lf 59930565189709) (lf 126455917625396)) (node (lf 101715631349911) (lf 62128917192783) (lf 63778251751474) (lf 101715631349911)) (node (lf 385063) (lf 1794139) (lf 3244303) (lf 385063)) (node (lf 522450545680990244) (lf 141302345474209) (lf 10201653272) (lf 522450545680990244))) (node (node (lf 401425) (lf 48933166964805) (lf 139104127639757) (lf 119860189937736)) (node (lf 4093911069) (lf 6107586579) (lf 141303956054201) (lf 4093911069)) (node (lf 58827831894059) (lf 68725987057693) (lf 3342667) (lf 58827831894059)) (node (lf 33539064422427) (lf 522476937181675588) (lf 16107044871) (lf 33539064422427))))) (node (node (node (node (lf 1335429) (lf 12819325099) (lf 522476937181429796) (lf 16912539772)) (node (lf 1712273) (lf 128107132035269) (lf 139104396091597) (lf 131954818023496)) (node (lf 10537361557) (lf 14765719700) (lf 136904768684216) (lf 10537361557)) (node (lf 129204227498147) (lf 14832853197) (lf 3318163) (lf 129204227498147))) (node (node (lf 1613957) (lf 12819316910) (lf 130857387475110) (lf 15435874321)) (node (lf 10537345173) (lf 6241787981) (lf 7449960495) (lf 136354072559706)) (node (lf 14966841503) (lf 66526963769431) (lf 17249050845) (lf 14966841503)) (node (lf 495422350444281894) (lf 6376087639) (lf 12080685108) (lf 495422350444281894))) (node (node (lf 1417361) (lf 55530236715075) (lf 59930564976683) (lf 126454038577176)) (node (lf 711652314142883974) (lf 14027448523) (lf 141303419314385) (lf 138553901154406)) (node (lf 11409866915) (lf 136903762043081) (lf 3227907) (lf 11409866915)) (node (lf 925745) (lf 53332555735073) (lf 15704563818) (lf 925745))) (node (node (lf 1695889) (lf 56630687948871) (lf 62129722662989) (lf 109963645616186)) (node (lf 7969822190145161576584) (lf 101553310987325458780586000) (lf 8389566517) (lf 7969822190145161576584)) (node (lf 127005338427555) (lf 423388948615217178) (lf 3277077) (lf 127005338427555)) (node (lf 12349513876) (lf 9445746397715736690848) (lf 13422878792) (lf 12349513876)))) (node (node (node (lf 1597575) (lf 4094124061) (lf 15839568068) (lf 12080783412)) (node (lf 1812127763) (lf 8560262142083443753096) (lf 9298240007368015970476) (lf 123159664394326)) (node (lf 14832345237) (lf 1761367) (lf 1925339) (lf 14832345237)) (node (lf 1053944579064430763) (lf 16980386013) (lf 3342709) (lf 1053944579064430763))) (node (node (lf 319495) (lf 491552) (lf 136905372803303) (lf 16107044881)) (node (lf 1237015) (lf 13758980293) (lf 132507192058063) (lf 128657893703776)) (node (lf 6509830175) (lf 66526426882073) (lf 141304224751857) (lf 6509830175)) (node (lf 16040452267) (lf 123710025195727) (lf 13422862408) (lf 16040452267))) (node (node (lf 1417373) (lf 15369543875) (lf 495454789460115498) (lf 138548666662936)) (node (lf 18143619768329) (lf 14966972619) (lf 9445818463007429755056) (lf 136355548954736)) (node (lf 6778363941) (lf 15101272217) (lf 3195149) (lf 6778363941)) (node (lf 3959857203) (lf 436900846807679008) (lf 16644087928) (lf 3959857203))) (node (node (lf 1433759) (lf 127008023044291) (lf 68726792429613) (lf 125356808634426)) (node (lf 50031738707987) (lf 132506252353737) (lf 8121122904) (lf 50031738707987)) (node (lf 3288653833) (lf 1810525) (lf 3277089) (lf 3288653833)) (node (lf 3355754518) (lf 6778806339) (lf 15033491552) (lf 3355754518)))) (node (node (node (lf 873787397950718084) (lf 68723570860077) (lf 56631426072614) (lf 13422960712)) (node (lf 10403111059) (lf 58829979607107) (lf 7584211051) (lf 131955757547606)) (node (lf 423355959239458838) (lf 423386749323493398) (lf 2072701) (lf 423355959239458838)) (node (lf 7315267629) (lf 9298167940976811278492) (lf 1105925) (lf 7315267629))) (node (node (lf 1368199) (lf 5033730115) (lf 136904835899593) (lf 16912621692)) (node (lf 47830836387863) (lf 14832738501) (lf 1076488969238724782) (lf 126459138850916)) (node (lf 87046200935750735069642768) (lf 66526426767385) (lf 141304157634800) (lf 87046200935750735069642768)) (node (lf 8781505959783715651750) (lf 122610245099727) (lf 14630821978) (lf 8781505959783715651750))) (node (node (lf 253969) (lf 1630279) (lf 62129722712141) (lf 119858847760436)) (node (lf 396334361072549896) (lf 16040845519) (lf 811091) (lf 396334361072549896)) (node (lf 1368103) (lf 136904298930377) (lf 3326221) (lf 1368103)) (node (lf 3959840803) (lf 141302345490649) (lf 1105937) (lf 3959840803))) (node (node (lf 1187857) (lf 8486466157489704943750) (lf 139104127639781) (lf 136351925076026)) (node (lf 1286173) (lf 5839151171) (lf 991320) (lf 1286173)) (node (lf 3221520392) (lf 68725718605901) (lf 3350935) (lf 3221520392)) (node (lf 16644513972) (lf 7181459523) (lf 15436144742) (lf 16644513972)))) (node (node (node (lf 303109) (lf 8389107765) (lf 130857454854342) (lf 15033171985)) (node (lf 10182836931263069331460) (lf 1679437) (lf 7584211023) (lf 125358956118106)) (node (lf 10671579287) (lf 122060287959190) (lf 68727262249020) (lf 10671579287)) (node (lf 3984766962290204688420) (lf 6510338135) (lf 1187973) (lf 3984766962290204688420))) (node (node (lf 684626317392527492) (lf 13624713411) (lf 1117024664621449416) (lf 117657945423896)) (node (lf 5838725143) (lf 5436465223) (lf 508967238280806448) (lf 138553766936676)) (node (lf 1335331) (lf 14564384921) (lf 3162371) (lf 1335331)) (node (lf 7583703087) (lf 1004422578034032798) (lf 15301910628) (lf 7583703087))) (node (node (lf 647199) (lf 47834058006599) (lf 59930565189677) (lf 128654940913716)) (node (lf 101715631349909) (lf 53331750395977) (lf 8389599349) (lf 101715631349909)) (node (lf 6912598055) (lf 51133398212635) (lf 3260687) (lf 6912598055)) (node (lf 522450545680990228) (lf 9445746397716005191888) (lf 12080021511) (lf 522450545680990228))) (node (node (lf 663569) (lf 396356904081195016) (lf 139104127639725) (lf 123158724870216)) (node (lf 6241394717) (lf 14832836805) (lf 136904835801273) (lf 6241394717)) (node (lf 58827831861283) (lf 12839366271999406604316) (lf 3211601) (lf 58827831861283)) (node (lf 32439015923739) (lf 522476937181675556) (lf 16107233392) (lf 32439015923739))))) (node (node (node (node (lf 1597573) (lf 104466155389082) (lf 129757943210180) (lf 10200743953)) (node (lf 1204243) (lf 7969930299079227113608) (lf 139104396091565) (lf 136352864600136)) (node (lf 14832345243) (lf 14497120404) (lf 2072811) (lf 14832345243)) (node (lf 102816082649251) (lf 16980353243) (lf 3342701) (lf 102816082649251))) (node (node (lf 1105927) (lf 12819316894) (lf 132506789404901) (lf 15436226662)) (node (lf 12147957909) (lf 7315529805) (lf 7449927759) (lf 138553095848026)) (node (lf 1318945) (lf 53332287348761) (lf 16980484317) (lf 1318945)) (node (lf 12819243183) (lf 6376054863) (lf 12482723845) (lf 12819243183))) (node (node (lf 1679505) (lf 55530505183301) (lf 495455339820105802) (lf 128653061865496)) (node (lf 963857191810515078) (lf 14027448519) (lf 8892402629997261095088) (lf 131957099724906)) (node (lf 3557072931) (lf 136903762043033) (lf 3326211) (lf 3557072931)) (node (lf 97318457409680) (lf 436900847076180048) (lf 16107044869) (lf 97318457409680))) (node (node (lf 1302663) (lf 98531217821735768159698950) (lf 62129722662957) (lf 117660227125306)) (node (lf 7969822190145161560200) (lf 101553901283135817486237712) (lf 7852564533) (lf 7969822190145161560200)) (node (lf 95668720124038) (lf 423388398255423514) (lf 3162395) (lf 95668720124038)) (node (lf 1482900) (lf 9445746396616225063072) (lf 14362402902) (lf 1482900)))) (node (node (node (lf 1335443) (lf 8389107771) (lf 1892455) (lf 12482723857)) (node (lf 3025491222364862709779) (lf 1663051) (lf 9298226494919463764140) (lf 125358687682646)) (node (lf 2214846491) (lf 423386749323591750) (lf 1925307) (lf 2214846491)) (node (lf 1417261) (lf 15101304989) (lf 3252619) (lf 1417261))) (node (node (lf 581639) (lf 393248) (lf 136904835915977) (lf 16107315312)) (node (lf 17044108140563) (lf 14027432133) (lf 132507192058031) (lf 131956428636256)) (node (lf 2214830105) (lf 66526963769417) (lf 141304224751841) (lf 2214830105)) (node (lf 12819226791) (lf 123710025195679) (lf 14362001413) (lf 12819226791))) (node (node (lf 1679517) (lf 15369576645) (lf 1941613) (lf 102266661453876)) (node (lf 48930482233367) (lf 16040714443) (lf 958563) (lf 138554572243056)) (node (lf 6778429477) (lf 16711885001) (lf 3244301) (lf 6778429477)) (node (lf 483379) (lf 436899747296051232) (lf 16912449541) (lf 483379))) (node (node (lf 1695903) (lf 127008023109831) (lf 110016824881924623227781164) (lf 126456320278586)) (node (lf 10404368998033204142098) (lf 8855378520966094717072) (lf 991348) (lf 10404368998033204142098)) (node (lf 3221536804) (lf 53332555817037) (lf 3178789) (lf 3221536804)) (node (lf 311318) (lf 6778806307) (lf 15301640199) (lf 311318)))) (node (node (node (lf 1089541) (lf 68723570860061) (lf 60480052314150) (lf 14362001425)) (node (lf 1220629) (lf 12175256455500821782594) (lf 62129856929871) (lf 136353804124246)) (node (lf 10805829787) (lf 423386199232135190) (lf 68727329366077) (lf 10805829787)) (node (lf 4094009381) (lf 1826911) (lf 1089543) (lf 4094009381))) (node (node (lf 1630343) (lf 5033746499) (lf 136905372803273) (lf 98966247473176)) (node (lf 5838675991) (lf 15906480325) (lf 1974385) (lf 128658162139236)) (node (lf 123705863938201) (lf 15101272279) (lf 141304157634784) (lf 123705863938201)) (node (lf 1450033) (lf 122610245099679) (lf 15033171973) (lf 1450033))) (node (node (lf 385041) (lf 43435608825923) (lf 62129722712109) (lf 123157382692916)) (node (lf 396334361072533512) (lf 1712209) (lf 811059) (lf 396334361072533512)) (node (lf 3154436131) (lf 136904298930329) (lf 3162383) (lf 3154436131)) (node (lf 3959840787) (lf 141302345490641) (lf 1187975) (lf 3959840787))) (node (node (lf 139273) (lf 1646665) (lf 130307900350669) (lf 138550948364346)) (node (lf 2214830107) (lf 5839151123) (lf 141303956185305) (lf 2214830107)) (node (lf 1400875) (lf 68725718605853) (lf 3342663) (lf 1400875)) (node (lf 16644513944) (lf 7181459491) (lf 15704342535) (lf 16644513944)))) (node (node (node (lf 565253) (lf 8389107757) (lf 130857454854310) (lf 15033573472)) (node (lf 10268876947) (lf 5436448843) (lf 7584210991) (lf 126458467762266)) (node (lf 14966579355) (lf 118761685827734) (lf 68727262117948) (lf 14966579355)) (node (lf 15906218155) (lf 53332690001951) (lf 10200743941) (lf 15906218155))) (node (node (lf 900799099506311300) (lf 13624729795) (lf 1925227) (lf 119856968712216)) (node (lf 118207768879251) (lf 6376005711) (lf 62129789599792) (lf 128658296356966)) (node (lf 2885984291) (lf 123709622509769) (lf 3187075) (lf 2885984291)) (node (lf 401453) (lf 1843297) (lf 15435874309) (lf 401453))) (node (node (lf 9961593105864873607174) (lf 56630151028807) (lf 68726792478797) (lf 131953475846196)) (node (lf 101715094446217) (lf 62127843418185) (lf 8121131109) (lf 101715094446217)) (node (lf 843815) (lf 50033349713947) (lf 3326223) (lf 843815)) (node (lf 522446697188851732) (lf 8302034753247350751392) (lf 12080701492) (lf 522446697188851732))) (node (node (lf 1187977) (lf 396360752573235208) (lf 139104396091621) (lf 125357748158536)) (node (lf 6241361941) (lf 14564237461) (lf 140754200363224) (lf 6241361941)) (node (lf 10994736874783114616866) (lf 12839492374438441746460) (lf 3342673) (lf 10994736874783114616866)) (node (lf 32989308665898) (lf 486444291670442020) (lf 16643981319) (lf 32989308665898))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe042808107ca14cc37480ad0dfe1ece26981ea8dff1bfc31747b18852107a3d1c33509e910ce0f680850f2e02040218047046e0e541f284330c6614cc31786350c36186417983a50f460db437fc70f0f421bfc30844338f2e08dc02380430c6a07b40428081072a0f9430c84330c2a0ca438946ff8a1e18aa219c6ff086a10cc29a47a389ba1394319860d0f26182414c86150f1710d437f429986561db2143c21d09ca147a11bc525053218cc11b87970c3607b41b687a30c5e0a1c3c586ff810a01fc37f47a3810a020c3d14287850e189c215878b8c2a021404083e50c3e0e6c3c54287810a02041f2861f0936021403f839b0f161854127828704aa10441f884b58a0e18aa14cc2990c5e141c31584b50852189c1f8849308521ebe3bc86268f5b071425f44b58f2e13fc2948408846f08dc28384b48af710a420444b580c60194259429f8856121a11bc4910f2e186c0f6808501020db423f84b5087e12ac31382990c660a7c30f8237065e18542afc433090d0a7e29883e4853311fc04280830a5a10c426642378736174c03a83c7079213b426784d1082610441b08363057a08dc14f810f053215ec2ba855f02ba017a25ac47f010a020c25a8427080e133429685310c66187c12786150f4f0cbc27a44b580c6019425a47978f2e1e9c1a586328ab7156c02f47ab881a188a3d4c427080d1e9e3cb84f309ba0e3431a47978c36187c3d286330676186417983990676186419087968f4b0c8427a47a388fe13222ebc0610bae029c05180c48f43114c28d4793810201fc0f883530f251e5e1a9876d0c111e3e109851e83db07b4032806107760e041de41ed8f2e1e3c31a836d03da1e7e319879b89ba13ba0f6c33b09fe07b418f82550f36188c21884290c5e189c20bc49b02be105a3cdc4e30a36118c317842d0c4e16761f4875683db0cec27f80ad03da188c271879b0b3a1cd4306879d843a147a3cdc4e3086e1e6631784630a3507b621884290c5e189c24d815f03da135c209479780ca01841e8879586d20ee23c9c0a701cd1e46227851a8f1f01940308387071a0ee23c6c49307e210423c5c2e3065e0f1a2cec0610bae011c2ce80c50022024412983068f13072c0ed4787812e1e1a0fac1f5014e07da3c3c243060d1e160a784008f070d1c39a44cb810a020c296842d09951e060b584ba8eff09ac217834505151df61a285048ef704cc1e4477982be104a3bbc2e3078d1dd60e281728ee7071425d477187d611441fe476f896a13223b6c0b706211c4609987108ed70fac1fe4769894210423b3c1cf03d51d9617184b88ec70b8c26047618942104a3afc1e90ebb05ac11547558eaa18cc26f84f3864213ca3adc2f50a791b761b686dc8eb3116428e475782be10523aac14f0c1a07843aa833b0c311d560f88609064202dc1a7834b0c2a187c3a9c0390ea51d4601c87508ea704cc06a4751826602dc06a474f87d611441fd454d8a9a017a3a6c1cb03d51d2e096822e8e930824116454b8a96010229fc3370c3114f629f853c8e8f0984187474582f205f41b1836101d203b414a829108f915e62c885788e870acc1578406895f12bc0b2841e8e7b09bc39e4741802609b420e8423095e059a39fc50907361a9239ec4ad08391cee05381e68e73170c22c85ba8e6f0d4c281473583e2140a399c1c504551cc6130839d061d1cbe1a9850482eb07140ba4403885a10c4201472d87e21ca613084108e4f083c10041718602079a00fc01f0b9605c427a401f816e007a388c2e30799100e2df87270b75007e2d7833b080616bc0b880ad063e095400f4705847609ca00fc01f00321c1413e85aa8e0b13fc21787290b7d100e2d7833b0b5e05c405686e9063e095420185ab003e006413e4403803e007400d801904d616fc06b81330b6e14bc29983d10b9e171c181824f0b760fa42718463080505c605b81708df31204029417182e2172c2d78333066a16dc2d5870509dd05c637c83210e2205c237cc5af019e02b439485bf0df216dc29985c70e570714117472982be05c2393c01f003a1c02243c24f080d121624284868e4b126c1f48410880b0fa420a43ff87fe133c202472385a6132a390c26b08391c7e0d780728e3b10b427f471b87560c72382c4df0e0a16ea243c48700a51c6621b84fe82e3007400c81708e2f093c20546f986621be220cc4a10831159e2c885668e231c4427f4715824a08a2389c4dd09e11c4600e801902be05d42df81c5085a171a387c20f0a3d1c3624580528e170cec28247098676140a383c20903fd1c1619f84dd0b9e1c0e127838d06051c061f484008deb095437a46ff849e0a3237ec42909fd1bee1a784fe8df316ac37bc26b0deb0ce418f46f38a6613fa378c4e109e51bbe0e6821303b51bb61f483fc8dd7029c0f881e28dd30cec18e40cb8396077411680cb03d51b9e2058409056e120c02941b385a606ca372c3eb08a21122371c3eb08b2111a0d9c1b300e51b6627286d882c702f405d816182c2058c2a0c54100011b8605b81ea8dbf057c0f446dd84860c222acc39100a515362ac85438082150c2a646db8926104a29ec53d000111f600080410a7a16442a5447b88fa11ec02946d9843a14722c9c26b0635150602f85410b26156236bc55900bd1b5626f84ee8da71b4c346832f0cf11b4e19283290cf9) (ReplayFast.packedGroup 6 0x1ccc366482d89de1b0a412c13f067613fc2148825105716b4362482985c61eb2413c15f0ec1209619d84ff0852208c19d84ff0a0e16b421484310d8215a435f84950f59208e2d686aa90431b1c17186828af315e42a5480d803600740ef4569885210c42b482e30d81064e121840a827f20340c9813e903f1d1c344481d88ea10220c9c8031026195c32a865303260c841918651100e206e2d6865a83270bcc18783111036182c2ee85a309fe0d4c1a786370ca204cc05a825d079208bc116837306de064c0dc854c903710a421a865b04c2194240cc47f102f10c42044569885210d434040f783ba08043f6822d01ee022c08780ef013215742b445df8ac20262276c429083904fe09f86610bbe13b22ffc1c50ec504fe09f84ef0d2d04fe40c8237027e205a11bc4ef0d6104fe11b81cd0b9617fc10487ed03ba08040ff87c5045603a4076813f029606e404c85610aaa14f41fa817e848309341204819839a136c179869b102f08dc352480d901a205632c8813839a08243af87c4837706ec25f480d901a2014329480d901a201432a4811885a14020cec14d041606fc0bc819c901b0bcc4028663101a203e0e784da901b0fac405c5070cb92026076847c900f10bc27f461b80fa01e41e645778c360034004800b00e5067622e819c800300042bb480584121702401c8030d360e94346480387360e74345473f8e7e1ac2400c2c905a20a2a3ffc20f04551ff617082db0a9906b60d681b102891f1e0b2842480970b4416682408093012c02483950f8d1fee01b8033063d1fe632486450fb218ea3fbc13307951d861f887608feb1ab41b886a08fe71f34302c45907f518061f583fa8be317c436384590d7117f60358067077517d62fa85f98bf20cbc19a86408bf319f4199863a8beb1ac432583310d0d00f603f803c8be3114c23186b68bdb0c9c1e445e98d520ccc32145e5816e18fa2d4c5a90bca146a2f3c307021a0c0a2f2c51d0426195c1b886548bc7164419285968bbf195c32983250cc1176e01b8035084917560f887ed0c9117460a786ee8b5316a428d45c9869e171621785048b8307340a781da8b7b0d3c2dac4350a0916b60e786de8b5319ac1b886688b37053437640158b9200522cbc5b10bc916562e885e28b2316e42ef458f8b9a176a2c6c5c50ba9162e2d685948b1316942c845758b42163a2b8c5c10b19158e2de858a80ef16a42c440738b6a15d201fc59b0ae100c60108030804f165c0134017802e158a01ec021007d00ee010803c805301dc014803a801b0034039400b801601ca004c00900e500562fe80148bcb179c00a45e38c0a00522efc5ed0029176e30080148bab17e400a45958bca00522c8c5df0029163e2ed80148b1b17d400a458b8be200522c4c5e3002915d62f480148ae3175400a406980d20052033c067002900de01b8014806b00d400a403180620052013c0270029158e2ca801480d701ac00a403380660052020c575008100062ba800080bf162402f45478b12151a2a2c58f0a8915762c785628aab16442b844e98b1a13a22a8c58b09d1017e2ae805e80831554020454f8a9e01022a3c551008100062a380008a8b15140004741801a1d020b1c02b02c5058601681608b0b13942c2475989c61d62249c4930e5910661f884188f1f13943c747f1864a1bc2377c4e50ddd04d603c81348133006c04c409b8036026a0a9c01d02a5099e017826685cb01f4172403b803200ea04ec01b01390b9e03e82e68efb10d43be4705806e1c1213ac03704e909c601b827084e700dc139403f806200fa178c08505e10bbe04282ee8157008c05541c78106071a0e4c083039104e60408138807b00c401e41b3806e06ca062c033018905a601a816882cf00d40b340c78066031a09dc0810275094e01282528f970ab43e547ef865a1db23f6c13304591fae0aa82550845155e2ab805e8b0b0dec111851e8aa701042c285528fd3114c28e47e7812e07723f2c4d90ed91f8e1b8851a8df3090c200448389061be23f0c3e90936104a3efc1cf0401089e09081250dd10896113806d04490c4e05b832b06251f7626b84108fb71ccc3574559872615623ecc2e309261f5e22984b88fab083c33847d3839e07a238fc0350e3d1f460118025060d1c661a287188f9f0cec18247cd87d20fac35f45578b22155a3e5c23d05351f26352834f0cf51f1e011802506111f160e681da8f87072c37047c188b2146a3dfc1c509811eee20586228f170d3c3c5476f80860e1c1b686350ede0a1c306476f80860e0430f876f0c661e4c3dd86088f7b144430847bb8c6a04cc2888611041e08b23dcc3390b251e6605181e28f2f0e04021476f8f6a0e1c0214527829e077a11bc32509e1010e0218633046e1b543114473810a020c24884a1099211cc31540438f32010c1c6861f046e188c3cb861b03da0db41cd850b0a0e149c27f86110c561dbc3178451092a1ee4313842f0eca18523dcc49508a20fac2e980750b321c9422482550e8a0c6c17986188edf0214041806300ca1c743b747b786620f223ccc52500851dde191877688671e4c306404383da02143cb80810086011c1ca83e50c6a08dc31184e306da10cc31985330f311bfe1078732886708dc311863509c613ba11bc797046e010c02383950c6a10cc0f6836d0dfe1e7a3dac79b0c69)) (q (ReplayFast.packedGroup 6 0x150613182650a8111c623884088ddb0bb41454275847609d22dac6ed07f50a9623181c5054a13022b9c4e70b690b06110812f04610a9623184e3054a0b043b942a58a3a146c110821f054a15ca3b8c3fd09ae076a3afc11b0271164630f800b001216420b9c49b09c605ca3aec33b06351c9e08e80c48db70fc436d470d801600340194701863e0b4438246ef866a0cac34b46ed84860c0a30bc2510f51182e1d2868e8c07024405545d18506173e11d82528b8b0e0418245c187c20f9c16482ee8b6b053c3b8448989121c322c9c10907cd07b60f685928b53008c012838d061507b6040808503da0f9a2cdc38d0609164e040808507c915ce17280410afd0f16127842b08150cfe19f8702855b0d24109c38110a5016e19f85928053022c014821300b6083c32b870f06da0ab432881130c6e0d4c18182430789159e1918261082213541874549885a14121e2c22d04561f4c1e283c302da0a02156c70f06f20db4107851d042e182c2d184370ada0d3c32c83030eb211b4121865d0a861524156865b07d21c043ae8412855b10dc25582ac8a93182c2ee8491055a196c25384a9107e1b5a156c41f02aa1f4a02dc0290a2a14e402d413f866204fa10bc37b042e147a095c2e3066208dc16e83cd06f604aa0b9c7e108c61e0437640298116016c33182130a5a197c32b81c50c1617742d1822b045e0834105812d00520b8c3b184bf089e127c24d849d0cb61b5c2a184650af61962014c1c5045e04b4115820b041a0bd432882ad038a182c2ee85a3097e0b843fe85430a9200a40ad8172855b182c2ee85a3093e127415686d700fa19642a1846509810bd6099822e855b125424d865d0cb611d414f4259847a0ab41294213811620ca108c4310a71051e21a8716826b096417a40ff86720c0a07bc33d0609022e02d8567011603dc07f86b280bf017c09a40ff842618742db81cd100a1aa40ee86ef042203fc04b814706b615ca1acc3590b6903de29682090fb5022e04580ef01ed097e253825f08211626127830685eb0bd4187407d80fa1ff22b0c33b0aab10a428240ed86b2171204cc3450b25022e0e6875f0116180c2e786a704121f140ee821103fe080416f822b028e03a407681b90131022e2b3805b0a5a0b7c045817f84121cca045c1cd0d4617ec2e38209045a08ac0ee87c5040207fc10881310372022c0a38099813215842aa853d105a05fa095c12b0a99161601e80e68adb0d3c429456780b6159c28a8536880f11c4203456789de1b442b385ad0d85159e2b3880510621aea2b3c53b00b508561b982148a4f025c29342df84121fb207ec32305c61ddc07e83cc84cf0b7c22a84b8842b03a41b14191807209f202fc05f0ad904fe01c827f04ce0a02046c2090401016e09f805b011a195c32a83710e1d023602d813f0cae0d6c38781cf011a085428e819103fd02361bd83790c16168c2a58567039e07ac04687268377127c0dd458188da166a089c20f0fd9043e3068009001a002c2c4405b821e04fc02d8113039a084c3e2821103ba17440a380970d5215ce34d861d0b6e17ac0e6821303f216a43c7844f05560db41bb854f0f9e1a3417984db0402102407684290a8a0fcc35541138f361ac202dc10f027e03bc3cd86a500b603be1b8878e811b044c04680ee821f0d6c09f810f0ae503fe0e6821301fd0df61be85470b0115ce109861d0b6e073407fc78f0a3a15cc07f81dc8ae70aac1be858304220102087c10f027d15ae005858e821f0d6c2c2805b0b81017621485f280b716140e682130f1e14741b683790422185c40687c503ba08040ff8147012e022c18283210c36150c2a785530ad615f42ae857300b60174089810f013205fc22988568c2f1e3c1b681cd04260e7440688550c2e1f9c3e748558b0a21522e0c35b039a084c3c7836d06f2170440682010ad6044c0f54857879a035401c82e690ab0e8c0e682130f1e0de42b5820085bb0de416e471389421b0a318c2d90799007e04b87ce80370cec1a9863c8033006c00c801f01a5170610986310b8218843898321065e184c429c24f060521460a3847c909f0bdc0468310909b0934181456b839a08440ee8547011615ac077480b874e0c3a09fc13f10161424331484b8cbe126c32d48498cba125432f480b827e202c28486b2908f128435648458d5e12543564843868a201a420c6b9092a1ada108c21102961f1241fc12d045920f60068009006920ee23c840c907300e41404825829e0ffa405c13f0ebf0d6c07bc1cd041203da13cc6ab09361aba11bc2e306620f1a09fc13f104a09e435986a90cae08dc3af85070d591d7e19d81cd029e0fac3c34279904a04fc40986590cc6195440582791065112e17d854484f30e6c22585f306760fac3b884010cbe090c21687190606196c328836d04f21da2225c39b033a073c0a483eb0c1617742d184db105a0bec2a2875f07d608342a7845b06de0a4422581fb06c9099e1198266906f0b8c312c495097117ce19d84fe84f718942f9854c84f309ec13c83c68f0f10043c381de906b109c2044831884e20c2416c3f505f2136a245c48b08192096412882d09de1b42416c82d106713bc330482f86de0b72416c82d09de082428386c904561f140b5876085bb0b741e3482d905a13bc104882f106311fc204482d841220b421384ef105f) (ReplayFast.packedGroup 6 0x3bc30a80450e2e188a021c231008608da118c0450c4603bc12d404381de1854022862300861e2c31940438086187c19982310c1108de27a863281df011431180ef082a0ea440b863281df0a9c13b80430c3e018c03080650c5e0ea431983a10c4e1c1424d80ef0c6a14242bb83b90736159c3ae861881df0ea4319862f0086187c031806100ca08fc315850d0a1e15dc308839b06e203bc3068793046e18221d0c0450c460e842bd416b89ca05aa1d0c3a10c56113c021861f0c5e0b8c233423f88a608fa1e3c39b06e20f1a233c6250c5d0a9e15380450f750a9e1538633008a188c218862f0852189c021861f05c6126c3d642a788ce011431184270c5e103422782a688cf13ac13b846708750e860228623089e11d41d04467882a01143d54433801e02aa20ac0450c46113c23f83a08753010c3d3861e874308fc31a42a7808617fc30f425b8f16185211fc79f047e010c30f80450c461e2c30a8609007204cc021861f008a188c3c5861506621dbc06b80d5012e02dc3e78618847f018c03080650f261b64087423186421dbc43341438286059a0f6c21f0a39039624e84be816700440554085832a066c118408385560a9c1e74081874218c203ac3e90825011603a81dd0c4e011436a863280ff119c2a54045808a010c30f808109a601fc30481330dc208bc30c81c50676001c317408180ea0114040862f0a0e1dcc228862a8103021404184cb085a14b400384ab099a1d54315844f0ed501d602284910daa18cc03a8627099618bc24a84b480ff139c2194075893618bc2968472808b010c04280830c6a011411f846308b218bc31581ed098e132429b84f7085a13e421b86270c2a0fa40af83a9094e12a42e9808100fe01d42cc81e903de10540e881d3015a096c07285450c1202cc2ad43a9885a1eba11fc63509c6018c03080430c3e01943f185770a3a083c3de4047892a1dca022c63507f20114023848f089e010c30f806100c6019427187e30a1a15da0f6c4910956189c0eec3e90ef1033611f8272808701d42cc83bf008618d40f680cd0c2a0ea431985330f1618bc1528622819b03341d48632819b010c31a848d0c22083c3cb834b03ba18644308243039e13cc0f5822d015a033c066831f04aa09f20eec48d0c2202043cb808506960f7c021863500ca018418683bd0b8a025c1078063039e175c08784e503b9175e3c986e10c1112360408797010a0ea4319834b07be0184032848d0a220ef2246c797075218cc021863504ee018c03080650f9e025c246853f821e0e0e2728382891b1e5c3e7886103da14cc1a58043008a019402385d7063e143c382823b091a15ec12944f3808618d4032806300c218243c9810f09ca1e5c30c87cf03961f9a1d4c0430f690e0e10e81cb03b907b6021863503da0d2c31984dd09e506f60de870c868702d41d4831082eb00e40ba433f841e1472109c21f0455010e021852f042618ca021c1ed0a7e0214040804307c60194030830d0a120ef2021c3830085084e36a8623067e18241a186190f4a084a1a1c34309de138430680a70b350cfe4388619067e1e8c30a4871865a13d2437c195045521b622c83fc90d7079c04b80d690d30bcc26d432583a205640f44213861a0214040806100ca13d419283290c3e185436a862304260ef402183de90cf029c1824275851609d41464865904e19c2431c1f10075218619d830288970be4225458186d6144408b810301e10b76271858085b30b741e383c905b203ec2a6485f8f721bdc09180c48aa7167c303855290bb028c05480f28aeb1824005800d001215d2428c1cb03d120f63f881e903d6057c05b86448ff7196c2d6864e8fe31a442d686668e1b070c2a6400380061c32244c003091111de00184768e93000c41e4069800601a22fec0030bf9019e00180668067000c019406b800601aa01ac00300691b9e00187fa806f000c01b45db8006176a2acc0030ab1120e0018482890b000c24245cd80061b9a029c00300a511ee001847a8b730adc12945b186a203822d4c0030922126c2ed8570829b02a40f34149829a052423e40d1816e03422d2c4370b430d5427f43a786aa201a15fc3b706390456075811482df06fc0a6816e809305cc00a402585e60e94188402385e60e641884021879e0afc17340078a5a1c72001c0030b4a008c0f340058a661c72001c0230042001c0028003039600942d085a9074e07ac05680e1024e1d240248076874f0e9c2d885a90b7200942d087f106a61732024c50b0a22012220bc261082d1f461a980e08de30cf418343a7804a168419e87d082d708740e581db03d205ac10e822a8297052c428425d874e097418745a9804a16841a687d08b1f046406340258de216e40038005000600942c784e1019608742788595064216a2378c007000a000c012858f06661bc2012c003000a001c0128595043a21743f685b8804b001c0028003004a165c19d87d0804b21742dc8007000a000c193802500e60bcc1cc876c90bb0d2c3e8485b83e6140a42cc4e50a39215e0b3842490ab128c2ab483f816607aa012c02500460e1c1844297846a0a5a419c0bd0621203611780fb04551dde1cc87768ffb138427747e187c613dc1ef4771829e1dc23edc46300291f1608d813a8f530cdc182415182a21daa23bc47908ee014a3c0c2610625))) (q (q (ReplayFast.packedGroup 6 0xabc1f3850301ba18ca3fcc0cd0486143442a878b112a205c27183fa819b14242a080cd0602079c3fc47718ee219dc36286890d9e1a6430680288ee322343b886650cde105c3394771911a18243b886510646195a3ecc4e50ca2197c32d86570fb219723fcc4290ff61fe40b586768ff3182441547978f2e1fc444888bd0dde134c3fc48c98756045a3b8c02909a2223430486510cb61cc432b40cd819a150421484310a1a22543b8860910351dc633786730ce2126c3aa42c580de0b143b843b589ca00a2066c541019a1434466843508520c1443380a91192119c1db83b50ba609cc18f48c9886210d412888cf10ce10a446588c8919f0bbc03782c91105232e18280a910ce21b431942cd8b5a1afa066c541086210a421a80cd0a1a1f2c03782cd058a1d7446588cd85fe13f40f248cb860a219c054813907be23263cb87f11122219437781cf0ff31b843fc446788ce0c72463c463118b138c19f48c38d0e1b4c34b87870e8d23060f38862917f083c10e864e917b147c28d87d508a61c3c33945418a12150245dc79b112922e605b8766916f1b2445ac8270d851bbe33886cb0d5a044c323432986521bbc196867891670d34433480985a209ca2a0c62310c620221f0c54107c122c633988130cbd22be33888130cb9025604a803289ef13dc32f48ad824604741b548ab8d561ca433e48a98d221db4322486f8d261db43234195897e065425c47c784c21d5a3dac09100650126004841500ca002c02445db8bb61f1c43783af075a002a3ccc6bb09ce1982240c1cb09010ca631e83290c75163e12187bb0f69039e07387990b1e038a453c6890d8a1ca434c48a58cda19c423a83eb0801045e1b583df022e220a3efc78b07f606ac19985190fbe19c2451c30503eb07d40f048a1829e198a0d5c1ab0a3e08fc3ea489f913e126c24a86be913f1b0425086c6913b10c421b825291171a4c1ce86ac8f1f1e3c445851a8c1b0984306478f8f1e197c3d0865c821b04340f347c18cce02dc31c44938926197a0d5c70f0cd9069e44080290ce219b43e08676834306ac0d381a0905720ac33b47bb8f761aec27186d0913705ac32f489989c2137c32c48978f9e0cec048831e83231a0c35f86930322191a44ac6cb104e1b12404c4ef10112196432866e80c712cc0314809901219d2233c46706d5224e33b88130cc5224635786ab0db61ab2447c6750cc20734100488d8cce1824329419184c2064200cc0190b3d222e33884530ce502360e6808c91131f2c11e806a910f219c18285d301461d2418f48858052220630c888088eb11d4327488386d603c418248818d7a139c3314283850621ea43fc66d10fb1aa4089864290f708ec13848798ffa193a43bc6cb09421b121d0c21d074121d633686d50ce921ce00480148db7057c36d47b589de1ed2078c09301e121be2c083de90db13e40f0486390c61374272866090c71b44270866290ab17c442a86bc8c2b138c30a4187830e051242ac6cb08a21b3a40bc6b5104e1ada404c8130cc103c608280f08da71b4c343869706461ac2249c65b0ca619742498650900b0fc420947f38fce1e2c30c87bc8fcf1adc34786b50cfe098412d47bd88020ccc0a7865c8f77137426f86bc8f6b1b2435d848d0da11c4e38986c88f5f1adc25086b48f2f1a243cb86ce8f5b1a641ce86b28f0b1e1434747ab8d560e7434847a58d2a0e74357479f8d5618bc32247978d321b2c24986c48f271b043b086c68f171f3435b83f10d691e1e34b839d0d611e161ce86a88ee315041ef40498092158a3b7c2af056a0f9a3b5c33d10cd1da605386f089931324117475f81d220223aac4530ee502ae18385e701550f561ea83d106051d2613680368e4f0bbc1f34597801a002400585968e3f114c25d471980a60944181470d858e09c231ac4a510a918ce1f3875f07b918c6375863c8c5f071417a462b801601840d5814483130624005462782ee0512262c4c507c11896148854c8c4707840fa81e68c3f066c437461989c6139432c40438086218a244c043091111de02184768017010c005400980860022006c0430019156602185588907010c2414485808612122e6c0430b9906ce02181b280a7010c029447b808611ea1c2c04307120e14029461785e60e643a3461587d621b22b5c043001a15aa308c15f0d551836267849b08211826272881285630f841f282b105dd181629987188baf0c742e9c091018916fe1f484e70f0916660d881668ae3010c1c5838f00a501de021800b0012003403b4467823a119a2a0c109027113de229865c89e7109c20f44cd80de01c411444cb8ca20ca432941c3843e070c11540c38186019a01dc04300751326096807c896b0d0418d448f89420772246c3eb0c0912060e7864e88eb053c33644738ce6118c3364467812a03c2001c0430012000a20ac043001600340048594875306c4022c04300890e862738770811707640454333887e0cca0a8c45d02a105262738786803b00740a4402f805e1502199c4e30fe509ee2df827a854f120430b415189ce054212dc3f10ed108fe27187c0846f139c4024231866e166a066c2cb019903be04a872680cb010c0058009001a15c2031c0430012003400585da80c3010c38f404580161d22021c06500c60184021810f01de18540228623046210d43fe86328463) (ReplayFast.packedGroup 6 0xb5420e43d387a60f5c27f41b38d0a12543414061859e01840d9841e806b00d401b84228753072c32c41b1884610740d884b2859f108c1d4841c85970b3c165841c85a7107c16984228db71b1436786db0d95207e35e86cf0ad21b2a40ac6c51017198c402c1cb0dbd1fce0068065104e16323c0c6990d8a1a243c0864c80ef00a403b454d8b8617dc314854c8fd316ec2f786210a991f9e2d6866a8fbf16b433b45918b2219fa0f2c1e50d551646340859103b91f6e22c865c85e30a2c14482af05e10c560f883148fb320a433247978d5a1b1c34185670c8d1e4e22887728f1f077435f477183a615123adc04d0b991cc620680f108110df617181bd097d098e131837c880f10c42034617825a0f32309c76d0c85162e26a881e8b0b0024006800b0b1515e615982f08ad31144023456786621c4227ec3230e61092e26b824a84cb09944054049801a01221acc3590b091316006856682bb138c0ae44a18646185a1d7c38706050ca62758328862b0d1c28242f785ee1d6a124c1f10a09065e08c81388117142404540b58412032a045c2fd032e1b14337806305ba02d432d84e5011502d618a82fd032e018c16e86ab0ad202d436286c104921afc44f87d684930c540318249075d045e4678116862b065c36286b5016a1b04231850d113e1dca0cbc2fd062a10d40318197016a128416e886106da143444a87d90f1d128617e8315086a018c0cb80b505ba1dc210bc49b0d9d065e17e8063032e0c0c27e81e0832f0bf418a80b500c60b74286843506da07840f887970eba065c12a878d042d0ebe0318578862b02d428688170ff605cc0cb42dd87020d2c181425f801621ca10bc2cd0ce1065e41386c68323002426240b58a1a02d2073c0a703e20d4c07340b585fa10c405a866f0d6a1afc36284e3119104460898644816b0bf4218878b086e02d43658877114e1d7412a825a816b0bf421b84310f26205c271878b06b6184c0cb84a10ce2170c2fb86290d261ab4191839d04be044444283af0d260e7419182610c5217dc2e184e30c8e064412382dd042e152c18a8075016a155a250c35b05fa10dc21888170f16184c0cb84e308b2128419f87290ccd184e3ae825504b6184a3c9c2fd0c2b0e041a580f10605184e2d686708bb7004406245ab89421a4a2c8c4a10d05163e35681330c8d16060cf818c8af311dc206456b8a36147c10784728acf002400587db0ac51506241840c898b002c006856288231214295440388061a4a0fbc1f703c1100e356864701a304cc0684249809a09221a8c0bf00650cce387866a85b30d444334297801a16420cbc5ab0c261a0c250819704b50446130836d070a063c2b383150a3e0f24254811105b107b6387866e80f71c3c332407980f201ec117415d88da07b203ac15d095201d2109c1bf0425065e11f861506661d6437182a9032e04041618579052d0fce298852a8777053c30a42fd8776142428682fd0da10eee284850d11750eb636386ad104212e21bec3f3082109260548248825f04bc2a6436b870222ca17ec79b116d092e0e587c70ca109261c28308847b00242b541e5904e1ab2078c24301e2018c2c78429085a0bf41c383810a2214340f2888106f9079629c873510fd069e348869302be2012031c1a7117a144403182490871069e11e80f107020e1c180836d048610c42868511034e07940f883ac847b14442a041e38d82057c3c941998d9e138c35c40f98cca16b434040f1902a163c286850901f2066411e80130a2200442c0823b049a092412583bb087203c4037806d0966215a078c36b01e2220c27e81e287770d2c46783de833310b421b8431047a144400885810476090c3ae8199075a1fcc1d7c35310cd06661a584c481f3144407c88150a1a163c201806d00e2004c121824d049206641dd833b00da10e44438881075d066620180710492092c177824d00da090c0cc84f9087207842ed4199869606641f344038476004c126824908061ef616a84b283c7078c440889c8807215c21c437d90aa100435e837d0d71100641286010cb90df635b87e90cb103e6284858f0a1a03e4288842d0862090c1be835307590df62c7850d01f21444216843104861e2c40b8895075a138c43387bc81f31424286858f0a2203e20ccc3050a06042406e813881f30eac1df824306b610b421b84310fce03e4271889481f310dc21684310fce1e2c20183fb0802066444a87df066606ac23580f90c520df2464c459067d131626283de8b1f142440a850d049a163a45ec24d102917f637385fc8977125425d48af85a20b5421248a583060512446c4950d9d1fa610e87e8902b144403141878d22123c34940cd830e002a031c509019a15040318815085a223444080290cda19dc23983a10c9d227601488af116219b42b9864e911b10bc12982b5085a090c466850d10ce21fe42a887f0d9e011c365487f911a138c43f488d90aa21fc30086ee902b018c2a080cd102a1434440802910c91fce3f98894902b090c28686eb07591fee36286bd0d9e1fe624d81dc875b22543778333102d018e2a080cd04860e041a587f9085e10b412c8253055e045c46483ad0506018c2edc881085a14341d7c855115e2294300881480c70d2c2e2850d022e0eb41d780630146176c0d680688ff315041a585c507021fe444e8533009e)) (q (ReplayFast.packedGroup 6 0x1b7c03243dd876e15d41d0825f05ee0c84006800b001215241f285950a0e1fca1dbc3a104be0024005800d06420bdc3738597006e00c419583270b0a0ccc14b43a18012002c006832105ee1b9c2cb83a10b0a0edc1ee832306560a5c2ba852f082a0f96190800d00160024018800301c6029c04b853e87bb0edc17b83210a050ede1ee83a10b0a12dc190800d00160024373859706460cac14b8575076e16541c6859b060603743b78726876f0bdc1d085850012002c00683210dce165c19583b70ae90f761d085850642003400580090dce165c191832b052e15d417b852f082a0ede0f8816b021d0e8625b82f70642002c0068009006e00c41d083b709f20a241788873049e00d402443b786420bdc4038065001a002c00486fb0ff2158a1d0c00d0016002417b85bd0ac617243fc8064866710dc37642f7847a0c84006800b00120bdc37385e285ef0c84005800d00120bdc2ba832d0dce165a17bc2f7071a1e6c20a42f78642219c3fe810e859f0d24381416d85ee0ccc2168549059e05b418243338c9a1acc31786ce863310c420387170e010bde36288950a1e1f7a174c307056a1f3a167c6b300360cec282864d06da05b401d81f30e820c1c15382b504a61ee43bf839705ae1fda0b6c16d014607ca0b6c64d012e23a4359801b026605b200dc3bf0d321934193801a84eb0d344264233890a02a41184033818202fc42b803283a70c6409182ce827313b42cc8422821709d4037880107ba0f940858138838f1f3c1838251072906ae23183a080f707840f88019054e01ec0d5823303a6071c347813f0c8508ce1cb839b073a1ee4345870f0a22199a0e3c1e103a606ac0f8801911d210b411f82330956107c0aa88d103c207c447481c68467163c34985ed0c8d071e0f380970a1e071a0e9c1e100f6010c0f888e90efe1ee413586f710be0ba40918795112d06ae00c88e9054e06aa03dc01911d20a9c03d81ab91da1aa203dc2a70032078403d851103e223a428781d3046618fc0d586468467074c28a82331066146a119c39b047e163c3db868283a7190c33f869d02660cc447741c78d26191c1938402835711643f1407b80f60064153850d035501ee0f081f1003223a4199807b0e1e18e203dc07b06621dec1cd870f0cd1034610688d28037006c326409d917219aa00dc7ad0fc900661b687c9003215240f8801b013a193409980d10f9e025c051816d90be1a24198803901ad03460998699064e02dc11780d502da07ba04ec36d0032006c2a481f111d20dc404e80d110061a2c31f813f864e1f92068c36d0032006c04e854903e223a43e482a7060a025c2868511110e071c478813f01a2083c31c41c789c61a4c22c88d8827f138c4788519041e23641938638820322242fe80670a22220a04ec36d0032006c1b8854903e210b447487c9054e1d043e78861014602a412186e710be12bc2dc825904a61cf402882af10ae071c26384ab013a1a7441987f509c6180204ec511076e119a047c5110d41006e2a481f1085a23a43e482a70d521acc08084e30e821f3c43080a304861b9c42f84af0b72094c02882af038e1234263401991d20db43e4832106a60cec1a7875100320cec1a98321117500661bc837b069e0cec1a9832103b2006400d86790072023a000c03902660354192827f107204fc05882330001023e099886a80330e7400c861b0fca176431d8325042604d42a7854b0aba151417b809d03a602ec427808e8fcb1f9437047518c9a1acc34c87510d1122ee320868d117602dc012869a91e3138c28e84590ddd1f26296852b0ea7053424245e586421f24345863f0bca1d4a477c39b079123b6199823f0a1e1ab2474c42d0a660d2c27f48d18fa61f040f748338d3a1a9c22c86a0854f10b43ad82a7029a014a290c63d0ef61a32256c833095a234223ec20f0a410aa6299834109fd08d61d983410639040627f8533000e1acc28281f10c821a3430e85eb0b6e1aa427188ed092212ac47486ad08b20fac28d8447064a1b840ae875902020aa411a81d308f923b627f85330a0a07c4320868d016e107c475c15503dd22ee28888ba91d3138c246c4ab091a1ab2473c7010e0a01bc2e940ab863e0c6c09180aa91cb20242e948e38246174a46ec33b0122237438048e18e9a197a46fc36d10c11c0619d87010dd1237619d80ab101301bc09183918e0a1d72055c5d3018a0c14008839104a5024618380ab01220044232c6e910120c7a011c0b7064e008a03fc46500fd236e1a5887282df0e7c05d85450ab6056c0dc816f101a153a46cc33f0ccd04be115822d037204ba46bc1b905e910860aa842080bf203425f82bd00bd097e006825e8b1b0034004800b0b19017e0e2815b00be08ba419c42708391f9e3f386aa89932034264439f873e20ca46ac26706f9234e105854291a310a416748cf8d5a1aa42b98656919b118c33147ef89a2137434c87ef0c99232e36583eb0d79232623b84088f971afc34987c70d050b2e16587cb0815229e36486bb08b21b42098c131045904ee45386ce821304ec084810b060922f61f487c691771a3433588b90c8122de271868e914f192435781130ce5227627f850106a607ca443c6430cda22e434746fb886a1bea189c7c704c21354189487f84e20b3a439c52f09fd03b60f880ec90af12bc005482585a2) (q (ReplayFast.packedGroup 6 0xa7c12785290912029418540e781ce0fbc35c84210396123624684ab82aa07a2246c4290e2e0b4a1f7c421091a1b3c0a784e70d2a03242fd85c7039612ac10d85090d4621a43a683ed07de02ec29e85df03bd12ae0a784e70f1112360ec889a8707025c1c141db829e076a1fec14f07f911c61a986fc81cf108432f80ed007a039a233c6eb0cbd0266217809888431bac32f842108ce04e436744678cbe0d1c2aa846688430d1c210865f03960d1c37e86b9029e139c0ed86cf0cbe1bf4233c6b909ce142c45841db843a076a210c65f09f2108435185110ce6182428486ce8843197c21086b9029e139c3c488b1043a142c367442186b6197c0e5832902721b3c297881d11c202b418e81e907720554036806a82730a1c1c1801f86da007a009c01304da04e2030c12500c1084628285090a061854108441d908e1aaa20bc87709c61eba209c8b70d31006e00d86b2857f0d1c06082be8133026439041b184e206c2201c31d0f8a03821f9c6710cd619cc332849510510f96136841c835f0d3c4034169835e05a213dc40f109601220cec65d0cbe15a432c416f85261892071c6950c7a159c346408181c60fcc04040e382de020421b803d08050206209816f085a0f9428386bf0a1619bc0e785090d3e191421b868110321ad413d80e30d560e6c1988133033a235c41f82150101104e0b7842d0a1610dc07c850b02de10b440c85070826057c20a82610fa6199a20ac78b0ead104e0b7842d1032141c3c58437067602ac12a8756880f201432a427b82de10dc01e827b07e6100e07383e487e714b43c183e484f705bc21b842d1032142c28483f30fe2237428380e309b2100c35a869f0d0219bc35586450d7e0e6c198813305ea08b40ce81b9041a20fc040c82f010209ea201c4d90dbd02ae18d831f0156048c2e9830687e71354179867b0f8e1a7a1f2c16f085a20641f286b5104e141c35b43e582de10b41f2865b0a1608dc33743e5900a16b4285864e87bb199c346863d05be194a0b7c5090a5a13fc19d834b10060d4c1a783210a0e142c40c84eb07ba01141f2816f030e0064290416f85e605bc3b6864082df05bc011863882df0bcc0e7876d0b3e1764303863b03d60c9412e8135105e05ba1f2c5e50d350116347804505e61a721eec52d11390f6612a8420879f182c34e42d5874a1db204cc345085e09ac04c82d5056d0f1e06886d6876f0e341f943af873a194a00bc01706350e8627e869886af133c22b817908910d260f883570aa90cce267844681ab09c438687228137141428184370a71022606a80d70112026a169c2d3084621ec205432984de20943ae41b58a5e1682006c2e3001902860508066831310a425b87e70a1e22420b2c00702ca062425881b4835b05940d6841e861f09b417bc31b07620ada178c183040d0ade18f81d306350a5e19486970c960cac343428b8ae21c6213ec00707660c7408c83de84cb02a41c7830484c71254323425f8d520e6c34e406b883e0b4c2594069892a1b32033c06700d601a4003423d86ae001205fc73d06360c7405f80c110ae1d220c8c5930c65058e053810f869a166a080c38505b1038e1c687c880ef1dd43f5827c80e710d42de824f0df6010c14683d90ad901961a08872808b184c347403f8c8e1a84193803785e61db201ac14d091100c615b8302804f0cec135842f0f72005e40082f0802b138c23187e2801b04cc19883ce801719fc2288682800f000c11e800709e900261a488528007005c14b800b001a002400a85950006009c08780770b2e001c01885090aee0e943f2857506ae07c405380e2802b002c004800d008a005401b8035007e04e4032805f893601260af81e909ae1de201fc03500ee165c0058009001a011400a8429086a019420b8584806b002c004800d008a005426285a90ee5009e00b8297004e14bc0b58414804f002c004800d008a00540e280770b2e005c003803f004e072c2d48035009215dc17983a503d2009405e805f061d012600b8297006a15d41ab861509fd00d603b87c30b2d005e0808585001600240068045002a00d4032849b0012002c00681010b0a00d400b8064806b10bc01a4017820216141df840f002e01dc2cb804500160034004803700620bcc039834f05e210d40248063075d005e03b859704c60e74080800b00120034003803f002e0994188819102c6104a0c8c585077e0114005800d001200dc01883e9032210d41a782f08203002c0068009008a00542d4800b001200340228829002901de0058009001a0bda022c00d0016002417b800b001a002401b8031008a161412f8297086e165c1a7828900ee01cc084828b0a1a0402145c00d001600240188003060216c409f857480ef00340058009008a161421b8031006e0d3c144824f0ac6097c14b828b05ae165c0038023078e15d42ca80e70a16043c2738076808b0024005800d05ee165c01b8045032212b4032826108621d5c1f884710b190116004800b001a0bdc2cb88bd00ca10b401b8045084504fe1ce813e85ef0cec373425f86aa0cca003c0090016003419082f70dce165c1db85750742097c01b803107ba07c408783e5052e0c8c2c284370512090c127856302d60e8412f82f70642003400580090b2a16fc003806487cb0bdc1ee83b70aea07c408781cb06420e8412f85330e3a) (ReplayFast.packedGroup 6 0x374378423d88520f9c1c684c70819061617782b308190476214827b015a1d32085c74305dd034e0aa87b08147196432f846311020cfa02bc4e307f6146c12188de80ab0b6c40b84e300aa076c06940558a2a1e6c45380550dd6028a02ac2690a2a1e6c45383d7023a0a242f880570a6608f40998327030a057c085822d0336088402a81ef083202b437a40558e720a3402a85430afa0f5c14482db0be212dc35b878f0952129c2a682e707460f2a134c5150f36229c2f880570a6608f40998269073620cc28883f3822600ba134c23d0792042e28c822c80b3144401740578a2a1e6c45385f107ae0474064843705b617cc02b8185027e08f202bc43705da0d5401d810a80ab0a3402a805700b209a21ebc51507861eec27788a685d7013c17582b50c650f0e14483c3030a0b6c19d878b02be0f5c3ab43c38512098416d841485130a2416dc5f10a2a1e6c453842d05b614cc11e83c3014604fc0c2833b0a0a04cc0f9807b0a2e08b21e1c5150f36229c2f8842d0e5e07c40b580d285b714542f8879b114e0b6c1e183ed86a61c721e1c515047a17c43cd88a7085a028c1e180d300f617cc09f8412878714543cd88a70be207641d3c1f310210b6e2f885150f3623a4453428d88d6117c35b42898d6a116435f403384da09bc019423d847a1aa2134c2690d6e11b42a6426988c211643f4423d88b21ab20c2c69308b21a3a08ec68308b219fa069c7db0cb1028e32384590c850046008811d001d004604a811d0021011e29783a6805f034c023864f005e02041f6402f805e08f40c2866b0146011c1a5819383e615520c2c673014600ec017823d0c72034c1df8193030908f60238475047a011c32780d307d908f60518639005e020433981750cca10bc1a788730785064e214834f049e0a241468269090d028e023864f01a6064c11e86770146051c336423d805e064c0d780810a5e19cc33581c507de0b6c11e43ef835e0d4c1f74193808e193c069819307db0a1c33b4193810219cc0c9866b0cca00bc26083f3047a10a440e423d810219cc0e280470c9e12042d3860f0bc219b4115821903d2056c2964193805e0d4c023864f047a19cc0c983ed0ced064e0698286808f1bac023802f032623a4339834b07db14bc28386fd0ce215a43364047805e064c47486730cee0fb42148409089e11cc23c80470ce111ce0c9802f11d219dc1f68429081609441a5826500a50ffe214879108110fb6069866d0597138c2b54259825208ba0c9c1e1008600bc0c9867301020a9c33b866d09c601ea0c9c6390cd6034c01784b7027e199c0138185801a1992076c2dd0ae2144c0c2814481a703b40c9852f0cee034c0b5864e81a703b40c9852f005e0d2c069826504b210a446482cb0a52144a12cc02f01da0d2c00280d306da219c152863910c2090c0c9852f0cee183c2f0866d08e6096427185290cd20ddc1ba83fb07fe135c1f6801d016207aa152c34b000a005a069c02f01da0d2c0c9852f0cee001433983bf0b4e183c069827700e60a9433640d38cce03b41a586650dd618e43e080390656009433480d30b89064e01780ed069600141b683a70cca064c37586390706199c3e0832b0ac700e418280d3812e034a1c1c34b10c20994319837b855e0ff20c9c0ed069600bc37e866d0c9e001433981930cee15cc2b14193805e03b41a586fd0cda00140d5867281db00bc076867300320dec19d819286f703b433980810cee00bc00c864f06da0de61c183048327199c32783530f8618e2076c66b06f603b41bc867706de064a1bdc37b06e619dc0c9c5090cd103b633581930cca03b41e1c66b0c7212dc017803b004e04fc33340ed805e03b43278481038a1d2c1e182db85b603921e1c1c50b4e183c2f0822b0432150c36b837d82b607a20c9c66b05c613040c983c306f9064e01782e30f7e113c2d3860f0bc2064c2bd866c878719ac1e1872a898309dc335849d0fb10df61d1861683270b8c0de837d0982127c2ab807e80ef00e40c980768ac7141c338431988621bca017c02f0cde0c6433985630aea159c1a785bd049e10d402182c7851a0a2416384878af2121a2b3c15f0acd15d618c86730ac619bc0af802f069601cc2b3c6650dd618e401c87748ac719bc402864e880b095420c4319880a193c337815f005e1bac468886505920c62202c8050cdd0f863808306805f0f84336866f02be199c2d3860f00ea158c19280bd017600bc20245638cde057c0f743e18cda19bc0af833b080a0f5e12a831f059302b40f7426b85de01bc16483e0802f0d1401d88430efe10bc135801707ae12d229fc4dd09c219dc0b1864e8a5b07143a5880d0992155c03f87be8a530cdc38d83ab070222b44414521814a13f62448408898b114c41b43fd85de0b1c1d8831a8623139c1fe40f3861a0c42051c4e70f39019e0518066813f027c03340938126019a043c08700cd004600880f2801f003c07940c5801e0312063c00f018d0f36324817f0c710e661cc82e30eee0f341b884c489f7039c32444f98dbe1a7a263c44f102a1b6413dc27b0cb5131635981330c9912ce05287d0862322a41888747016e18ea1f1c3df09f60f8a258c79f0d8112be34c876d0c9912b624d87ad0d321a242c5872888cf0efc3d24421814a0e2418240e781ce1b040af885108cd076e0e581da87df))))) (q (q (q (ReplayFast.packedGroup 6 0x19a0c9c01d002a227c27d8491016e064c11182f3074a07bc1ec8316832714443b3802e829f007427d833b0696085c34a40d38326007600a849501a61b2c00e835309fe070c29c81ab029e21020e1c015049221220a7c01d113e12441a487b11092023e0aa8850803b125400e808f01a61b2c0a788550a35053e24a889f003a023c06983ff0d95007644f849501a61b2c24884d309c60072047c49504c6034c365849d093e07140e1822b058209642a687d506ea023a071c1c108d21d8a069c01511b62114069862f04c5034e44f801511b6211424e849f092a124439781f11092053c0e5801d9082034c0f44015803a00542848223113e10bc0d9842903be125427d80e3009e1a541d2829881c7227c0ef849509f610bc0d9803901ce00542848223108a0e6c1988133027e038c00fc0d7003e0f220efc89f002a10a4420842f03be1ab4297834b009e140c349850b005e08dc42481f11172191a0efc6c7093a127c44f80150a1210bc2148841077e077c3758849029f071431485c30bee08ac10c852c803b00542848223113e10a4420842f09aa1364179801d0d26013c19d884503be1bac424814f0291007624a80150a12088c44f842f08520bcc34a804f108a0e6c27d81b3066218b42fd82f905f6135426888410ef60db41b9836f10c2007437c42238d46125435041df8d420e6c3cb41098d0a1a0c33f800b03be1942070c3530212027c07041df87d60c4200ac89f085221040ef888d07d6215424a801500ae1a5200ac1df092a13ec00a8615042f04fc42241df802a077c30a86ac83bf005444f842910821b2c0ef80f110aa0efc10b836d10c21a4c181839d06a61e5a10bc4e30a3505761798298802b227c2148217111a227c21480151082077c10b8855044613ec34286a300721b6425284a30d0a13ec31685c70bf6138c28d815d06ee0dd42a38543009e159436b869502520cac0444223913e10a424a82179082215436386cb0d42138c0d581c5093a127c32e851b02ba0ddc1ba854d0dd609641314015913e10a410b86c70d961adc35080150d59085e44f842910aa088c10b82250d661aa40d58656844b089c11283710d3a15cc32a422791021e84112c6bd0ae6198a111c6cf03321a8c3f186ae842f227c21481df092e126410b86b304461bac3204223838a10a4354869b0bd616dc30e823f06ee0dd43ac821f0a86096436b421790aa085c2ff8688842f085c1b885ff0cf5085e3758217001a19ec00a867e842f190c00a863e83bf10bc44f41db842e1b120e4c4e303b5004e21480128327087427280cb09f506161278435069e0b1a0a5c1e707261224180840c81db0ee408d842901b712cc2e640018002052c330400183e6061406d865301da18dc00080cd0cbd000632985c90ca2103c2d185dd096e127419d8555009e195c19882e30001036e31b85c90ca20cac05b813f0cae00941a588e90caa155432f850d01b5061632d81f3030a064c1a786590a0a10dc3fc865e8327196c0af86370ca20c4c329833b01220b2438041858cb6057c31b85bd0ca200e418986530e1610c43ba865e829718dc0a5865b09de134c3d986e1015a194c37b87a30ca1052e0af81e909a613ba076c14b03e618dc0c280ed0cbe18bc32b83410aaa140c32c87730a5e23320c2c65b02be07a42878480829719740a588270cb5052e32e81f301da197c2b485610cb103b60f980cd86761522043c0c500de064c382404f81820d0406680ed009e0f441c5838f0dd21d7430185cf060d013e43081c904761ea406080cd04a6013c21987b501da021c14e83410e3614bc44081850f52025c43082430a1e052a051c0a3005d072606087a9068212d418f83b30ba5052e42a888102961af4367874f0d95052e20086210bde16ec32c83a90d3a1adc42c8223105a052c0ef40ed8682140c06680c103e503360608341019a17cc1c1838b0ae20e3421c81970ba209b420d830700ce22940764197868212d418f83b302cb174c2ed8253060d03361a080c1019a12d418f83b307a2174c3d440cd8a5e0304066819706da0594287852f10aa205c3c58057103d0596017882b0dfe05920cbc86111ce1ea2066c341019a0c3c137819710c21ea41298067055e06b60d6827c832f0d04187852f04ca03041c083d1071615c43748253015a004418380670bae089c17888eb01d905960cc856b0d9d03361a080c1019a0f54183830305ba0d0413286e90022175c11384390ae214bc136841b00ce0bc407640cd8a5e03042e8823b00a20e2c15787a90c2a019c0cb83b1076609cc20d81c9019a08940b28512832f0d0413286e9032e1f82060c34101821cd40f8831510ce1da405383db07a20e2c1ac85d10eb9047644f851b08a6012435f40c18682030429785030a5e0d04118838d01ba0f9c1bd886081830304440811d030b00bc44980a39102204c051411d8182039c08e850f10aa1b6406dc0db0cb10476287881e81b715a432e40c181ce0d0408e84ff030a0bdc187826f0216036c1e8831d018208f41a840db8682141418782f704de1f3c06d809f076608f60d6800681b70d0418e80db07c506160328184823b039c08e852f0479067e0cf8206847b10a40c2c27b102a13940c286d90a1e1b6c27b8453100a1afa0c2c02f1026206a08ec4290682140c08e831d063e0ec43828185047a) (ReplayFast.packedGroup 6 0x63214cc41309a20a64271864d0d121eb419584ae8533190c33f878505310036271867f0c86013c00686a886bb104c26986e10c990cd60f880190465016627180590c850cbe35984e50cad0cb6038806d10fd0c6632f84e707510bfe32a84e70d390b9634785690d250b8631e87110cf10b1635484e70cad0b0e45c88d10b3e05540ad8733038a107c1058491072612fa15dc6cd0d92172c034808d06ae0dea12fc02f05be0f3206bc0d70309016614d84128033138c0f88643008623a435483bd0d1e0cec00c87b90dee048c400811300b20ee200cc4e303e2190c00c88e90d5204cc33f83310576097c1e442bb803214341e1851108fa19b2120c26d04810a7e1a583188537134c37040238c921a5401186a284ff1914011869e84cf0554124c4d303d108ce27f853302d90816261883483eb20d424180a50445075616182bb04fd05060a0830883830dec10141418152150202dc24100cd002600484eb10c607d400484eb11810026270805b0282002412781bd059e195a0dec0350819002627a805b064213840a686510282195c1c6830304a20cd431b8305014a014c0c7884d013e04f42d180090a0e142c32e853f052a0a441bd84d303d2080c0d1c1550c4d053619084eb0296228a0a0c05b09c213ac1df84f5065e050436985f90ca2052c3b541418642093c429848b0ab103fe12780fe81a30a44268835705ce0d7405c405b89be016c1c6836d00120d6c12f84df0d5222640f380a70c8617a43bd405b89be053444c80d10ed6190c02d844f0b76002426984cf03d207ac41f80b1040a0cdc132847b0d6e210414a82930892068c0a082f6829b137c44c80d10ed6016c119820481a300241ad84df079e226439d84df0d1e134432181c10ed9016e44c84df00b61aa412482d90f4e19fa05cc4d305d2080c0bd817d05e202e417e405b89be016c347889902c621c4321405b89be141c35b88990a161dac3218249066e03441cb831b04aa096c35a805b0f4619fa068c4df077e002428386b705220a4c33685bb09ba13440a6820b041a03441db80410afa1ae4420858306fe1e8c1b182e501d606f425f414d89be19b42dd800909a613440ea814c8493137c102c5e909e907560ff835d05cd053633684d3040100260048509029a137c34e840d09c2195426f869d049e19ec0f380a70f4618fa0a6c00909c2137c2848655006a1a72004c4dd0d4e13742758863029a0dac32684df0d7a075410280090f461a220a6c1d509ba137c35e850d0d9613ac4318249029a2232124c4eb09ba081426f86bd089e218c124814d829a120a124c4eb09ba1acc26f86bd10c61b3c3b28689049e0b6407f87ad0fdd081626e84df0d7a1434365844f09d60e041c486b309061b3c44687650d12093c12441d589ba137c39886bc822f0e0408b82c50535045e1c0811680d3005403441c18c860cb4347419580aa146a034c0690d9103ee0e0850b0cea0efc39f86a50b9606542268687052a0a4c07d81d5040603ac074838283830efc39f83f507ee065407d8686832b1a9437286bb0b96142c33a88270d860654170829f089e122422480f507ea0fdc0eb81c10975075e1bd81d6832b209c36186e50d7612e4227829e81f71a9435882e30fae1b440ca82670b96142c33a837b03ae0dcc10a84d9079603ec10041d785d20bf40eb8202824b0d9c1b2831706e60bba090c26f04da079c03380a9024218ac205840d00da106c23b8145040a1602090c06705fe18ac090812506390ef609f86a8875f04fc34d42f786220bda10dc2db0cf1074627381d08263086c09843a98d72020435e43a385e20ba20e8c6b5100a19620b7c6810d221a7c1598644805700ac0e8407980f200ac0b7439980f200ac29640d180f2034203fc07900fd04be0158079025d0e4e01584c8870700ac03c88d4837b00ac03c81bc86f700ac03c875e86b300ac03c8634862f00ac225412b805601e4095407d805601f2188c02b0a890bf6015853c85f700ac03c86d685ef00ac03c855a85e301e40158556808301e402042ef80f2153a175c0790a850ba603c854a85cf00ac03c874482c301e40b042db827e18ea16ac4310b990b2636f86c485830b0418142c78ae21ea2160c2eb04a50ace195829d85e60b52146c1cf0ce900b608f8206805700b401581ee83a307443b842898d5e18443ba427d875e195a134c6a301021a92131c5070029008601083c880c320940304259884e0bf2124c40b08560bf211fc14b006a14aa113c64911721a520dac435036908960a688c881b3036438042238aaa0a9c0f942198246174c174416586761d7418f812302c9085e463802e83bf14cc2d241c380e201b41de40df86da15b206bc435049e1c2c06f86f0812f0c8c1cc400d807204cc19882e301ae20e400680970db906ce34186ad001a191a0c9c06703e5053e29c85f281a7148c20440658a721bf200ec1f30e15005600a801d09f6034c36780650d2a236c10b4065803a034c36785090446005444f8065108a0e6c0a786c70946129427d80e70c5a171c2fd870b007607cc013850b036600bc41781cf0baa20fc1e3414f803a034c36784fb01ce227c00a832110e6211419883270d0a1a5401d802681a7145400e80e7113e005424880d31092053c27f853903261a541f282a5009e13b413781e70816042c0d6c301035a)) (q (ReplayFast.packedGroup 6 0x134c26880af0172142429483810da2218c3dd8697041e22cc0a08259055a1d6c128864b0d0e0a5c029834301ea09740ff817b088a05e417d847d05420baa05cc0af03f2002400286cd087e1a9428980b900f3002400285cb09a608040ff80e901d605ec0bc8078817300140048209076e1d4c33040af80120014366800500121ac426984d1015e1a9428486d110c61eec29b82590eb60e1408980b90c9606dc08080a710ce0c2419e824d1186035436184ab084502e6002850900121ffc36840af800a002435885cb09a61344149829505220e6c10a80af0c9602e406780ed02f2082c0ff40ed85d20bc41ac817b034a055c0eb40cf800a00243a586b0817313441cd821505220a541498009000a172c0dc81bf00f204b40758115011a0d8c05c866106da1dac34b40af89a2001400486b10736085414882950b96134c17a813311ae06fc03c82e901d6045410180af02fa0bf2002c00909a6001406780810a0e1424285802f01da03f413486af09f6171c363813305ea0f0c0dc81bf107e01e2076c34f028e141c28580ed0dd60e3446d80f9050a0c0a07ec005069e051c06785070a16020407686eb002a071425f82d701f203f42b4864305ea1aa207ec3910c8d03e6297838d04ca18ca076c02f0102145418c817f0339033e00280cf086e051c0cc842f021a0f32067c005028e033c04c8218819f00140a38881069e14140f8805906b902ee31d81130cf9018e36281110d55001600286eb00c6020405d80050a1600bc283801501ce03e406783530dfa10a406ec5250a420c12067c0630a0e020400a851501760f92031c063000902ee002803500c71bac031403586a602041c6852f0b360c0c39b80dd0ede1702002c03501da02ec34680cf0a12143416e8413000a03c414f840904921a52067c03501761a2c076803501761a341a586790c7a134c07e86990826018c27184e5053e099434a828b0072071441f818f02ea08bc3d9832503d2054c067815b0ade075417840fd869616bc26980810a0e14bc34a869305260a540f481eb107e02c40b086910dfa0b9205dc29b017502f645c802e800b0d2c00a829f000a105a05dc0ed006a190405d8165053e13ec01a84d300be07a4322815508520b4a05dc5070a12142c017829b0b3e191c31f8293052a1d9c46880bd017605640ad82f681db06b41ce84d101da18ec193876c81db06b41df803501fa03b400d40fd86460e7426880810a0e00543b6825d073e21bc2cf84fb01fa0e0a0d6c3bf006a06b4031850b07b906b601a86790b5e0efc00484d103b206b434c80810a0e142428586950d260054401868b005e0b8c14884b908a2115c2748215008106b601a863d0a2a104c0d68691054e06f63178694835b134c36f40ed806a018c27181bd043613441ce81c1035a0a9c07641c1877a05920d6c13f09f613140d686470c8a143c21482c3005d06f6320829b0d1903b61e480f3064618ea048c3d9065d018e4408063085200d4036c26705a5018e1ab8881006a13441e5829f065e0f5427283a10d8900d619d81d3006a018c03680910e0202b43d9406d910207cc2b04063806a074c07684d30a2a141c284850b003a005401780630852013c162839306320dfc17f82e305220a5425c81e908a2115c22281590b760702031c1d3006a0cec048870107b6174c3e7852510b500d60e9806d00c6052c01a81bd0f9e1024214818c835b13ec086c4cf09361de2031c06d03a603b419d81ad0a721bf42f980630bce0c0c20682b9072a14441b4808a80c70cec031870107b6174c3e7810d038d06b603680ed06760a3c132828b00a20ff40f1824108520ca420581ad03cd078e076833b00da099414584d303661c0441d840d03c60054124c44f0ee506ce05681ea831b2394380416587ae1932036c0ed009e074c19d806d033200340b6406d81da013c283806d0d521abc2b486ac80db03b40e9804f0a0e0054285802f04920554284851502ca0cd4137826d06761d9c056831d072e0ee4036806b056a019c0a28177031a094c181836d036613ec34283310ef506ce0d986e505450cd60768219059b141c28583c6856b0cec3e782b5060d074e07680e701821bac0e98881058a0e4c28382c9802a20a20e9c6eb01da039c060833b03a6141c2858015005e03e437e84290a4a14843e740f989a609ec3f382cd01f21d94222870683a70f2c032c33b00c903b62698081066a00f437581d3059202044408431053e0cec07641d3866a0204375888108620cec14f803d09ca0f54076c0bf0e7a07d40e980ed0842100a1eac4d30dbe196a19ac08106760f5444082190a9210b419a421989a61b7c1e6416586760c7c0b2821906350f56040833b04460f5416a80a9021a1f3a1fbc6df0c890d5e34484e50ca10a8e00481c50ee612fc0bf84e90aa20a8c41086ac85470a8c0e284d306ae11140ff820d0082154c17a85b687eb010427443e5858a0e4c414831887b7202438042b5856a17440b243d989ca18dc09f865287af138c32143d589a222040f98001086216f438584e50f010f3635a84e30d890f2e13d84e5102907460e8827a87930c9c07943c783c600bc1668569102d0e4617a86ac836b0ee41c840d7810206d40c280d700750f0e106822c8753188c43143938cfe139c328437f8cba139c35b436b80ce0c120c6c0510a0e) (ReplayFast.packedGroup 6 0x1f1c34c401b807623a4216807704660cec00d403b811e0cec043807700be00ec013804f02d9009e01387b90efe10bc1e9408f80be207c34c850f00ee02f4326408780be1fea03bc0770dd6205203bc6eb00ee10b402f8881103e143c449407786a6017c35e872f03e2198c45081cb029208dc465850f0ced017e0a380870122017c21480770692198c04782d280ef017c048829f0d9e021c34c81470d121934195842900ed017e3628091053e017c3674091810e006c3758091010e051c33181cb10161b1425582d28123021c34c81470d121acc191843108521b3c25686c4810f021c048808701520a9c33183470e3a072c0f48155040a13ca009c013068e10c439e803d05520afc15b885700660382054c08708621b140548315101502a6043809188620cec119408786761b3c0a38689010e1acc29c86fd03b620a2043c087085220ac28786da810f02440a380c10e160cec05086e90eba0314037811902160f8c2058171010d02862f983d107620ecc11e805a8123051c06085f30e160cec04883d10f9e21340c940918eba095437480ad0676024418787b50e9a079c33140918d8a076c3ee81ea80f706a40a14067910a00ba02ec8030a2200bc02e85150a72019c00c85ad0f55019e1da827c803310b400c81e080bb0284033805d02d609f42808019104e1eaa00cc2a7003201ea045c5150121019e050843f002a019c017808b067e029e00283328143222c286880281170174227808b0d5e118c20486a88117113c02e846708c60e74204868e80bb0174033c511100501761cb802f041e200c045842d0e661e92028c8990f31002602e869b00a21a8c033802f11d20022028c067005e014434e85690d42141c46386a680cf143c02886a10a1620cc02e869b00ce1a7c47486a300f300543b9405d89d6017413486a7014e01e4275805d04d21a9c1f984eb00ba09a435380a1014f195402881c90d390286275805d04d21a9c028869d09c61a8c03d869f0142019e028848f0d3901761df80510d3a12dc02e86a702e61a7c29c81ab035e195433d82e300a21a7402e86a708c60efc2d9806710061d940dd849d01c61bac095863e80cf0b8c028869d08c6138c19d86eb0c7e00e4198851b06da0c0c121828080bb014434e85690a0e1a8202dc861031a1f3a028c05d0d4e016c3518051054e02a2028c69f00a2029a02dc05b00ba12dc29c8067014e01743538349015305ac32a40a780b6029c29986a300ce029c1a585550852016c29986a3038a017435381f3044a1a8c35080150e3d029e02e86a700b614e405482a7014e1952054c63f0d3e0ebc345833b02be16b40f7802f015a143c18f84050d41029e31f87c302721a2a03cc6eb0c7d017602e805b0a5e0204275826900f219ec13188290d3501e60a5856c80bb020413184070d3e016c297869b010213ac13488290cf606141f7803a80b7017434f805b0c7e01e435180a70d160ebc18981df0cf5029e03c86a3086217ca050c50f0d4101e602e806780be1a7a02ec05b0c7e1bf402e868b027e0d2c34d405b80a211c434f405182be214437586548013073c27c40058012001402886c90a0e218c0fb8009000a0144364850701710146028873b00ce01441a680af096e10fc002800910c61e6433085090a160e34087884d0d4a19d404f8295052203e2028c005001201e402886970a121a941d2864b00b613443b640798012001432580af0012001403c86750dfe1b4203cc009000a016c02886970a220a74352405b80ce00140048051015e0a3c19080790d86028433a850b10c61eec0678265052e0a2c1278761060e05543c688a504aa016a050c009000a01e4361832100ce014434b80af0142033c1c6816306061e64127860d0d0d0286002800900a2192c45c869680f3019c002800900a21a5c03c850b0cea02843cc81631172192a050c009000a01e428486a505220a541908067071a142c33a859b00a202bc25b843f078a213414b816301fa027a03cc0050751019e004843f015e12dc03480af0012001403387550da1019e057800500121ac402887870d2e172c26885090a161a9433a8293052a125407d8215088a0b9c06884b907820092028c0af000a0024076868700a21ac4033850900f2110407a4067815e002400286d100a21ac407684c50d0d014606a806701da02bc25b8005066e028443182650516014420581e707fa0c0405385350c65028619b80d500ce00240028509071a1a9442680a109f901e624a87650d61019e057800500ce03b425b843c80cf002400280ed0d0e02bc24a8067066e1ac417184c50da214240804067815e0014004849501da1a1c14780670d4a144429488290d61019e0028009051e02a4361824101da1a1c057843f06b601e436888630a26131435882650516079c0538067114a106c18f88e3063501e61ad80af000a002424a80ed0d0e01e435882e3020303ec22284b880f30024002850b0cea145414880af01521b0c147824107f2172c050828b031e01e40bf820d07e902a600280ed015e12dc207843a814308c400480050a1619d41488295015e12dc21f80a9014203f633080f9827a0aea07ac44501f503b6002800901aa0f1445a40d5815e001400485690d7502be0048005015e19d4002850b0751033e00280b98e76218a057c1f90012001436685cb051e))) (q (q (ReplayFast.packedGroup 6 0xd430488bf0e66197a011c5330e120a7c30288e9000600d428a800706da003c1e681ec801f000c2d6802e800f0cec182886101b2016a001c00f0006001c2878187004a020400d850f001e0fe402a84e3000e1f3401185910a360d3c1b685b48047008c130800f04ee143c00387cd0006096c3e540258a1e005401181dd001d008e007850f000e1afc01185690d81008e00180070d22003c1fc850f0102006c011834b008e14cc32d85a50e6a1644322832b016e009400483810ac5008e28780070d7e003c040801b08b20fe41e680030d221aac28e813f043a004632286eb0cb5003e011802b001e05ac2878055089e000c003865b0ca613dc2af824b0dbd003e015850f00aa051c015850f00aa1bac00380030022005401880d1034e01740168323001d0046287802b00aa1bac001829f005a1444003802b0a1e015414f81e50dd6000c004801104fe1a42008c007053e143c0f28003094216ac008402d843619f2015c50f000e205c28786d90056001c001802d0a220a7c00480310926037c07040318a220d2c00180070dd601cc024816e805b1b640158011000e012432d4011800e000c28786eb028e069c068813f05b6004439686448057000c003850f09d601a43d7829f00ba107405c806480231bac323400f81e61f9426c83f68007008c287800300aa001c3c58057102d000e19d800f049a2134001840b0862142c375836d0066006a001c33b001e21341b6824d060e179c059850b00361444004801110ba175c1cb804b0772000c2b88181040e0684227802c8023003c126833b0bce0c1c059840b0a22142c4268011046a00aa008c06f0a22051c2f382d50a1604640918011005700c41ca401190da0ac2007c0070022051c00786eb00560314037812304e61d72015c33b08c9003e008802b114a060c007800702d2081a015c02b0676014c128803180621032019c007050e09ea015c0110a220024285801b000e051c19d850f009a179c38083db018a029418282c706da00ac22784090862039c1e5811c80571b6407186568023003c19d80070a1e00443da80c300ee0c1c182802b009a0e241c781b500e2062c1148206805700443da81e700221ed4015833b06a2142c00d81c7008e0002015c01106a21ed419d821103ce07ca008c33b000e1ba418f82d1028e09ca007c33b000e003c049809500ee0f82007c0cf0a220044007811f0dd1001e003844f0af6001c28780550047142c00d40078a1e008c2888009000e0054285801b01c600fa003c02b078a00f42148023000e0cec1948223056e00cc05f83b90236036a003c02b0852001c01d840b049a0024040801b078a00f401182d3065a01ec0b384090b9a130c276827100de133406380590966040c1034059811602a2015c02b00c900ee1f683a68057001c01580811102006c28d80230056020400d800706e21b6432b402b8a161444004802b0046006c02e80070a1e02e4047402b80560024011850f0a1200ec003801b002a1dcc1d6865f07761ae2015c50f0046001c015801b015a023a015c0990a2a143c00a8023000e023c3b986c70b8e13ec18c865f0d721a14200815111c20c940988245048e0bbc05883108047143c47480150696001c011802b0aa9008e288850f11d200d41a5800701220164217810900c2143c47480150045018600480610c6e0acc32940618396186428d836d00c2100412185270615018600483cf0d1e057432140598a1e23a400a834b000e1414015c1f300471dcc07340078a1e142c00d8023000e0192011c44f0af60152003c0070a16008c47480ef06b6006c016836d005603b402c84fb0d0a0cac3f240598046143c4748078805700ac01188e906961bac287884d08520dac41280a1036100b6057851a8057008c474804f03861c5428787bd069600ac08f885d060900ae011834b040e01ec181841f084a22bc14140078a1e008c474835b0dd60a94217802b03860184412806b000e01ec016402b8a16006c01188e90a1e0d2c03986eb054a01640ca837706ea147400a821f01aa1b1c2e3869509f61ae417786e100561b8a06ac50b0036143c01188e90dd60a941a5807300b206541b68015038a12f411782d7024e0352077c35b004623a41a586eb0a1e0e5c1d280ed00e60a941e786930ad21a52076c02311d2143c00a80ed0ee61a52076c02311d20d2c37586e90eba013c13280ef08520a2c090819f0811038e1cd80b88047142c00d850f0032005401f802300cb1444004403f8d5a1d54357402386b6142c00d80190dd6143c1cd802300ca015405c40238a1e017401180b908a600fc3494031857200c2070c51b09a200142728361074a194a06ac34b07bd034635686ab0d1a0fc445540cf820a041c3e740b986e21f8c057c4d1000a0d82056c61906e20652054c7e30a3a087432b409191d20264027408f919e1aba043c02f0ce901de19c85888013023c00486a500ee195436a80870d39023e00486a50f361a9a043c14d09e901de00487fd0d49017e1f381370821011e1a5837906da0a1a015c295005500d600d80810a5e011c01a838d06960c0c1828191055e09aa023c01b008e0d54439843501020b3201dc5391085006e00d803b00ee0d3c21b82328037017c344808700ee0cec00d805b02da0e2c0cb82550d8a167435e408780be1af400d86c507d2) (ReplayFast.packedGroup 6 0x142c00b85190fd9014e22f80518a16005a027c1cb002101360e5873b0021012e020858708dd01261908853005900361fc803700320fe401b800d003f142c043400d804e009400e845b08ba00341cd84a3094a110c220804d06e60bac17d80eb06ce1364101400d80a20fe401b852503f2009c1cd801d08ba116c1f58025009e1134006817d06e6007c0fe81fb0092012c00a82d90fda003a027c01d07d61114002804e80a300741fc803708ba116c1f58027004a113c285802b0032021c295836d015e01340068445009f203c26c835f04050036226836102fa0be4006404d89461294220836501d603a41d1404b88b6117417782eb07d607fc100844502f605f4075837b062e0bec12282570471012604382370021011e0e681ff011a0b9c0be82f906f5011600e801b08a2001a021c01d08a6006a004c387001100060008712807f0004028403d80020a3201dc001052d00de00088a6806b00044474033800221d2018c00110c500be00086d2805b00042fa402b80021cfa013c0010d61009600085ca8047000429d401d80021b2200dc0010d99005e00086d0802b0004343401380021a5a008c0010cc1003e000864a80170004361400780021aea001c6230003001c001848100020094017800f0016039c0e2837d02fe1d2c2d186590e662034105807d01ca0e62007c003001e001c24080010026123413d400f800600bc007840f000e0004012827b0412097c39980e6801f003c0088017002a0cec00386fd0852008c00d80dd0039008e0018609005d005e00a833b001e000400380230cbe194432d86fd085214e40008025103a0b2200ac013000e196400786510002197c00a801b0a0e001c000865f0592009200ac003042d004e0008025000600bc00982df09f5004e001817f005d003e00080070046000c0178029001e10bc21a81d0801f000c0178023000e00a400085f30a72035c04c81d0801b0dec00f400b8006008c00380670a2a000c01780230002001c0128029063205fc31786368003002c21680810036000c0178007004a008c014888509a2001427283c500020d4c0fa800d002603dc004836d07360d82006c3c500d9002e01180810036001c001802f00521394007865a800f1bac005800d002a001c0154015800600bc2d6800b004612c2006c147001a002c0128003005e005c35a8645002a0204089801a802b1afc00a87930d81005e0058027001600343c580150ef1003600686eb0016051c00b80278102000c011802f039e1b7c03140178dd6141c286803700350036283800d002e002c38480070069005e00580230a72001c006c00b0dd600aa005c00d00160204131400b804e003400b800a803f04941b78364802f10a406985f28017009c0068081004a002c07384fb002e04cc342833100721424004839b003d002e0068507001a009c04086eb002e00943b988290015009e013800d0c62009404081bc80331424004400d804e0094011801b0062003433c805d0dd600b431e869506620b82006c0330852006401880030036008c29c8783006e00342b5836d01e22182006c01b001a066201bc003005e0094011800910fa0dc41654033803200ca01ac01b004a000c017820f0dfe1752019c023029d00c601181af005a14e2013c02d0062009c2868003005e142442a801500361dcc0cc833e8063009c00186eb004a008c01782a70a1a0f14284801b027602ec26286ee804f000c3758025004600bc0048027005a00c421483c5103a006c09d8097017500c6013800300121bac012830d0046141c00d853906e206bc14c856a804f1bac0128031064e0c8c323863b005a0f1427d80270c8500c60188025073a0c340228009005a00dc323802709f500c600482f3004a0e7415383c5002a1db427d88290c75009e25b845100f10096013801b0046009435785070d5a00542b487730d52113c0c48408804f000c0178023004a1bfc35740258046000c0178823004e009406481f3005b020400cc0190035009e0118003004e1a3404e8024804f009c2b08023004a009c3be867d007200b41444027804600942db86a9004e1aac03a802d0d5e09e40e287250ee612fc117880d00fe0af409482f0805b008c0408007068a026a013c023000600bc0f08657041208ac0e280cd0d5d009601186410dd6000c01780230cae082401280810e6613ea012c0230c821bac1978003005200ba008c003005e001c36081c500461aac0bf82f50021001e0118003005e020400d80250862003c355870b000e0db4143811300210096040801b00460094375800f0d56191400183f2804b0204011800300cd008e1a5802511d214cc281802703e2008c015c003005e073c41e4027800600bc01a802511d2011c40d4025804a00c427d8003017900960158027004a002401680310d2900961ad8003004e00d428a80310d2a0094289402d86960b741288381109a171400180c10756143408b402b800600bc01a86ff004e013c0738032804f00b40f08031000600bc016804303e200ac01a851509f6171c35c8199041e00cc01386c1045a084c0ee8129118a15ac25382ab025d00ce0018227005d00c6001802f0dfe00d2016c02b006a145400180a280570d2c01a8073078a011c13d402580460d04001802f009e0094132828b119220ec2148701039e06ca012c003005e)) (q (ReplayFast.packedGroup 4 0x8601f84ee803f007c012803b0046008400c40258a620e34012847f0a55009619b838d060614c4160823b0155008e001803b09e2134427086370ca61db41d28018803f000c011801f0a0e0044007801d001201a405380ca803f000c0088209003d008e00184ef09c219443d186368043003c14e8012801b12141db4009800600240068011039600b2006c0030086005c00d80110a1605fc04340098012113c01b83b70089002601c8009001601442d680868013008c0078039002e00340038021003a142c39d8011004e0094043820900560db42ac8009031e0e6c02384551062006a015c0190056021c39d801104120f140f4815503fe00d430f817702fa00bc19e80f7109a051404f402f802a009c0128013005e04d4417837a804700e400b800d000e009c06480410022142c0a5823f010e01240118133045a0834041803c80830104043803900a1010616f8026807b12dc01287ed0336012a01cc043001a001c010802d889e20d436f800a80430034003801d089e0134007804f00aa008401680490296005c2af804280430764013813309a6009401e80870a16014c00b845308c2147c11082ef008215742bf80890072008201ec1f900790156026800f001a009c01282ab00aa021c09980850c5e044c116820d00950156026800f004e) (q (ReplayFast.packedGroup 3 0x1c007847f0abe0032007c00f00061ff413d400f800e0f14006c0030a1621e400684e11025003600180050ca21e9c32b4007800600342858087000a00fc0144005871a003c1a68005000e14c4176805e800f141c009801b000a003c1a6838d10a600742b480068027008c002400d80060082002c005001e0d341c68305014a0032002c0050a0e006c03480090ee50016283800f071a142c0018481002603dc0108275013e13bc267800509c2197442481e903461132009c00309ea13bc27084ca801f007c001838d004a003c008802b0026000c07f803f0a1602d4019402b8022072c370800e804b007c011c003059e) (ReplayFast.packedGroup 2 0x3000200440b58004800313bc0008030800b005c000c507001a001c00583c500060014004801d0002142c04380a70051002e283800d00060044004801d0a16021c0e6800f001600041f880a7011a111c26d835f0031003e0068007000a009c00a88310012006c0348764801b))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h27 h32 h52 h59 h61 h63 h64 h82 h84 h89 h91 h94 h96 h106 h122 h125 h191
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u32 (R u27 (R u20 Z1380 20) 27) 32)
  have u31 := (R u63 (R u32 (R u27 Z1541 27) 32) 63)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1451 u31 31) u61 61) u157 157),(R (R Z2565 u52 52) u178 178),Z3974⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1825 u52 52) u164 164),Z2791,Z4107⟩,⟨(R u6 Z653 6),(R u106 Z2161 106),(R (R Z3100 u122 122) u123 123),(R u6 Z653 6)⟩,⟨Z1032,(R u106 Z2356 106),Z3746,Z1032⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1497 32),(R Z2643 u113 113),Z4001⟩,⟨(R u106 Z454 106),(R u6 Z1914 6),(R u63 Z2817 63),Z4135⟩,⟨(R u71 Z729 71),Z2223,(R (R (R Z3182 u61 61) u64 64) u190 190),(R u71 Z729 71)⟩,⟨(R (R Z1105 u82 82) u94 94),(R u63 Z2390 63),Z3904,(R (R Z1105 u82 82) u94 94)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1687 u105 105) u113 113),Z2703,Z4024⟩,⟨Z507,(R u7 Z1968 7),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4154⟩,⟨(R u1 Z804 1),Z2255,Z3319,(R u1 Z804 1)⟩,⟨(R u20 Z1176 20),Z2446,Z3928,(R u20 Z1176 20)⟩⟩,⟨⟨(R u71 Z301 71),Z1754,Z2762,Z4060⟩,⟨Z575,Z2025,(R u57 Z2950 57),Z575⟩,⟨(R u27 Z913 27),(R (R Z2297 u61 61) u173 173),Z3412,(R u27 Z913 27)⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2484,Z3951,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1482 32),(R (R (R Z2589 u82 82) u113 113) u122 122),Z3980⟩,⟨(R u1 Z370 1),Z1849,Z2796,Z4111⟩,⟨(R u70 Z670 70),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u125 (R u121 Z3137 121) 125),(R u70 Z670 70)⟩,⟨Z1043,(R u106 Z2362 106),Z3823,Z1043⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1585 u91 91) u96 96) u127 127),Z2675,Z4005⟩,⟨(R u106 Z466 106),(R u6 Z1923 6),(R u63 Z2824 63),Z4140⟩,⟨(R u32 Z745 32),Z2231,Z3198,(R u32 Z745 32)⟩,⟨(R u71 Z1148 71),(R u63 Z2401 63),Z3912,(R u71 Z1148 71)⟩⟩,⟨⟨(R u70 Z274 70),(R u106 Z1721 106),(R (R Z2722 u61 61) u181 181),Z4028⟩,⟨Z527,(R u71 Z1993 71),Z2909,Z4159⟩,⟨(R u20 Z849 20),(R u106 Z2260 106),Z3352,(R u20 Z849 20)⟩,⟨(R (R Z1215 u84 84) u96 96),(R (R Z2458 u64 64) u176 176),Z3932,(R (R Z1215 u84 84) u96 96)⟩⟩,⟨⟨(R u71 Z309 71),Z1778,Z2768,Z4081⟩,⟨Z590,Z2043,(R Z2972 u42 42),Z590⟩,⟨(R (R Z949 u84 84) u91 91),(R u125 Z2305 125),Z3445,(R (R Z949 u84 84) u91 91)⟩,⟨(R (R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59) u155 155),(R u57 Z2490 57),Z3962,(R (R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1486,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3988⟩,⟨(R u65 Z396 65),Z1860,Z2806,Z4126⟩,⟨(R u7 Z691 7),(R (R Z2193 u59 59) u171 171),(R u125 (R u121 Z3150 121) 125),(R u7 Z691 7)⟩,⟨(R u6 Z1067 6),(R u106 Z2372 106),Z3866,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2684,Z4009⟩,⟨(R u27 Z477 27),(R u70 Z1946 70),Z2845,Z4144⟩,⟨(R u32 Z755 32),Z2241,Z3304,(R u32 Z755 32)⟩,⟨(R u71 Z1155 71),Z2413,Z3920,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z279 70),(R u106 Z1736 106),Z2754,Z4051⟩,⟨(R (R Z550 u28 28) u140 140),(R u71 Z2002 71),(R u57 Z2917 57),Z4165⟩,⟨Z863,(R u106 Z2264 106),Z3376,Z863⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2464,Z3936,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1794,Z2780,Z4085⟩,⟨(R Z627 u69 69),Z2061,(R (R (R (R Z3075 u28 28) u59 59) u64 64) u188 188),(R Z627 u69 69)⟩,⟨(R (R (R (R u20 Z975 20) u28 28) u52 52) u148 148),Z2332,Z3517,(R (R (R (R u20 Z975 20) u28 28) u52 52) u148 148)⟩,⟨Z1417,(R u57 Z2499 57),Z3966,Z1417⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z1492 32),(R (R Z2620 u59 59) u179 179),Z3996⟩,⟨(R Z443 u42 42),(R Z1875 u5 5),Z2810,Z4130⟩,⟨(R u71 Z717 71),Z2214,Z3178,(R u71 Z717 71)⟩,⟨(R u6 Z1076 6),Z2383,Z3900,(R u6 Z1076 6)⟩⟩,⟨⟨(R u20 Z161 20),(R Z1661 u161 161),(R Z2696 u84 84),Z4018⟩,⟨Z487,(R u70 Z1951 70),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4149⟩,⟨(R Z786 u96 96),(R u106 Z2251 106),(R (R Z3314 u96 96) u127 127),(R Z786 u96 96)⟩,⟨(R u32 (R u20 Z1168 20) 32),(R Z2432 u127 127),Z3924,(R u32 (R u20 Z1168 20) 32)⟩⟩,⟨⟨(R u7 Z287 7),Z1748,Z2758,Z4056⟩,⟨Z556,Z2016,(R u57 Z2928 57),Z556⟩,⟨(R u27 (R u20 Z900 20) 27),Z2269,Z3384,(R u27 (R u20 Z900 20) 27)⟩,⟨Z1269,Z2475,Z3943,Z1269⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1800,Z2786,Z4103⟩,⟨(R u6 Z642 6),(R u57 Z2081 57),Z3096,(R u6 Z642 6)⟩,⟨Z1013,Z2343,Z3661,Z1013⟩,⟨Z1428,Z2541,Z3970,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z1454 u31 31) u61 61) u157 157),(R Z2566 u178 178),Z3975⟩,⟨(R u71 (R u70 Z344 70) 71),Z1828,Z2792,Z4108⟩,⟨(R u70 Z661 70),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R Z3101 u122 122) u123 123),(R u70 Z661 70)⟩,⟨Z1035,Z2358,Z3749,Z1035⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1500,(R (R Z2644 u113 113) u123 123),Z4002⟩,⟨(R u106 Z457 106),(R u6 Z1915 6),(R u63 Z2820 63),Z4136⟩,⟨(R u71 Z730 71),Z2228,(R u125 Z3186 125),(R u71 Z730 71)⟩,⟨(R u7 Z1122 7),(R u63 Z2392 63),Z3907,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z271 70),Z1693,Z2704,Z4025⟩,⟨Z513,(R u7 Z1971 7),Z2887,Z4155⟩,⟨(R u65 Z830 65),Z2256,Z3320,(R u65 Z830 65)⟩,⟨(R u32 Z1178 32),Z2448,Z3929,(R u32 Z1178 32)⟩⟩,⟨⟨(R u71 Z302 71),Z1760,Z2764,Z4061⟩,⟨Z577,Z2028,(R u57 Z2951 57),Z577⟩,⟨(R u27 Z916 27),(R (R Z2299 u61 61) u173 173),Z3415,(R u27 Z916 27)⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2485,Z3952,(R (R (R Z1318 u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1483 32),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3983⟩,⟨(R u1 Z373 1),Z1850,Z2797,Z4123⟩,⟨(R u70 Z674 70),(R (R u106 Z2169 106) u122 122),(R u125 (R u121 Z3138 121) 125),(R u70 Z674 70)⟩,⟨(R Z1053 u69 69),(R u106 Z2366 106),Z3848,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64) u160 160),Z2676,Z4006⟩,⟨Z468,(R u6 Z1925 6),Z2833,Z4141⟩,⟨Z746,Z2232,(R (R Z3210 u94 94) u122 122),Z746⟩,⟨(R u71 Z1150 71),Z2409,Z3915,(R u71 Z1150 71)⟩⟩,⟨⟨(R u70 Z276 70),(R u106 Z1724 106),(R (R Z2725 u61 61) u181 181),Z4029⟩,⟨Z528,(R u71 Z1997 71),Z2910,Z4160⟩,⟨(R u20 Z856 20),(R u106 Z2261 106),Z3372,(R u20 Z856 20)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R Z2459 u64 64) u176 176),Z3933,(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨(R u71 Z310 71),Z1780,Z2770,Z4082⟩,⟨Z596,Z2051,Z3052,Z596⟩,⟨(R u20 Z952 20),(R Z2324 u105 105),Z3446,(R u20 Z952 20)⟩,⟨(R (R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59) u155 155),(R u57 Z2493 57),Z3963,(R (R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1488,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3991⟩,⟨(R u65 Z399 65),Z1866,Z2807,Z4127⟩,⟨(R u7 Z697 7),(R (R Z2194 u59 59) u171 171),(R (R u125 Z3155 125) u127 127),(R u7 Z697 7)⟩,⟨(R u6 Z1071 6),(R u106 Z2374 106),Z3868,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u1 Z1644 1),Z2685,Z4010⟩,⟨(R u27 Z480 27),(R u70 Z1947 70),(R Z2856 u127 127),Z4145⟩,⟨(R u32 Z758 32),Z2242,Z3307,(R u32 Z758 32)⟩,⟨(R u71 Z1156 71),Z2415,Z3921,(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1742,Z2755,Z4053⟩,⟨(R (R Z551 u28 28) u140 140),(R u71 Z2003 71),(R u57 Z2918 57),(R (R Z551 u28 28) u140 140)⟩,⟨Z870,(R u106 Z2265 106),Z3378,Z870⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2466,Z3940,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1795,Z2781,Z4086⟩,⟨(R Z628 u69 69),(R u57 Z2076 57),(R (R (R (R Z3076 u28 28) u52 52) u59 59) u188 188),(R Z628 u69 69)⟩,⟨(R (R (R (R u20 Z976 20) u28 28) u52 52) u148 148),Z2333,Z3524,(R (R (R (R u20 Z976 20) u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),(R u57 Z2502 57),Z3967,(R (R (R Z1422 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1493 32),Z2630,Z3998⟩,⟨(R Z446 u42 42),(R Z1901 u69 69),(R u63 Z2811 63),Z4132⟩,⟨(R u71 Z721 71),(R (R Z2217 u105 105) u123 123),(R (R (R Z3179 u61 61) u64 64) u190 190),(R u71 Z721 71)⟩,⟨(R u6 Z1077 6),(R u63 Z2385 63),Z3901,(R u6 Z1077 6)⟩⟩,⟨⟨Z163,(R u65 Z1670 65),(R Z2698 u84 84),Z4020⟩,⟨(R u27 Z490 27),(R u7 Z1962 7),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4150⟩,⟨(R Z789 u96 96),(R u106 Z2252 106),(R (R Z3315 u96 96) u127 127),(R Z789 u96 96)⟩,⟨(R u20 Z1170 20),(R Z2433 u127 127),Z3925,(R u20 Z1170 20)⟩⟩,⟨⟨(R u7 Z295 7),Z1749,Z2759,Z4057⟩,⟨Z559,Z2019,(R (R (R (R u57 Z2929 57) u59 59) u61 61) u185 185),Z559⟩,⟨(R u27 (R u20 Z903 20) 27),Z2276,Z3385,(R u27 (R u20 Z903 20) 27)⟩,⟨(R (R Z1291 u28 28) u154 154),Z2477,Z3944,(R (R Z1291 u28 28) u154 154)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1801,Z2787,Z4104⟩,⟨(R u6 Z647 6),(R u57 Z2083 57),Z3097,(R u6 Z647 6)⟩,⟨Z1019,Z2345,Z3670,Z1019⟩,⟨Z1436,(R (R Z2562 u52 52) u178 178),Z3971,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 Z1469 125),(R (R Z2567 u52 52) u178 178),Z3976⟩,⟨(R u71 (R u70 Z345 70) 71),Z1837,Z2793,Z4109⟩,⟨(R u70 Z664 70),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R Z3102 u122 122) u123 123),(R u70 Z664 70)⟩,⟨Z1037,(R u106 Z2360 106),Z3756,Z1037⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z1582 u91 91) u96 96) u127 127),(R (R Z2646 u113 113) u123 123),Z4003⟩,⟨(R u106 Z460 106),(R u6 Z1920 6),(R u63 Z2821 63),Z4137⟩,⟨(R u71 Z732 71),Z2229,(R u125 Z3187 125),(R u71 Z732 71)⟩,⟨(R (R Z1132 u31 31) u151 151),(R u63 Z2394 63),Z3908,(R (R Z1132 u31 31) u151 151)⟩⟩,⟨⟨(R u70 Z272 70),Z1696,Z2710,Z4026⟩,⟨(R Z521 u91 91),(R u71 Z1988 71),Z2902,Z4156⟩,⟨(R (R (R Z840 u82 82) u89 89) u113 113),Z2257,Z3321,(R (R (R Z840 u82 82) u89 89) u113 113)⟩,⟨(R u32 (R u20 Z1181 20) 32),Z2450,Z3930,(R u32 (R u20 Z1181 20) 32)⟩⟩,⟨⟨(R u71 Z303 71),Z1763,Z2765,Z4078⟩,⟨Z578,Z2033,(R u57 Z2953 57),Z578⟩,⟨Z937,(R (R Z2300 u61 61) u173 173),Z3417,Z937⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2486,Z3956,(R (R (R Z1319 u82 82) u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1484 32),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3984⟩,⟨(R u1 Z379 1),Z1851,Z2803,Z4124⟩,⟨(R u70 Z677 70),Z2170,(R u125 (R u121 Z3148 121) 125),(R u70 Z677 70)⟩,⟨(R Z1054 u69 69),(R u106 Z2367 106),Z3849,(R Z1054 u69 69)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64) u160 160),Z2678,Z4007⟩,⟨Z474,(R u70 Z1938 70),Z2838,Z4142⟩,⟨(R u32 Z749 32),Z2233,Z3301,(R u32 Z749 32)⟩,⟨(R u71 Z1152 71),Z2410,Z3916,(R u71 Z1152 71)⟩⟩,⟨⟨(R u70 Z277 70),(R u106 Z1727 106),(R (R Z2726 u61 61) u181 181),Z4030⟩,⟨Z532,(R u71 Z1999 71),Z2911,Z4162⟩,⟨(R u20 Z858 20),(R u106 Z2262 106),Z3373,(R u20 Z858 20)⟩,⟨(R u57 Z1223 57),(R (R Z2460 u64 64) u176 176),Z3934,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z311 71),Z1786,Z2771,Z4083⟩,⟨Z599,Z2054,(R (R (R (R Z3073 u52 52) u59 59) u64 64) u188 188),Z599⟩,⟨(R u20 Z957 20),Z2329,Z3472,(R u20 Z957 20)⟩,⟨(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u57 Z2496 57),Z3964,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1490,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3992⟩,⟨(R u65 Z405 65),Z1869,(R u63 Z2808 63),Z4128⟩,⟨(R (R Z709 u31 31) u143 143),(R (R Z2195 u59 59) u171 171),Z3158,(R (R Z709 u31 31) u143 143)⟩,⟨(R u6 Z1073 6),Z2379,Z3896,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u1 Z1647 1),Z2687,Z4012⟩,⟨Z481,(R u70 Z1949 70),(R Z2858 u127 127),Z4147⟩,⟨Z761,Z2243,(R (R Z3312 u96 96) u127 127),Z761⟩,⟨Z1158,Z2419,Z3922,Z1158⟩⟩,⟨⟨(R u7 Z285 7),Z1746,Z2756,Z4054⟩,⟨(R (R Z552 u28 28) u140 140),(R u71 Z2004 71),(R u57 Z2926 57),(R (R Z552 u28 28) u140 140)⟩,⟨Z898,Z2266,Z3380,Z898⟩,⟨(R u57 Z1234 57),Z2467,Z3941,(R u57 Z1234 57)⟩⟩,⟨⟨Z315,Z1798,Z2784,Z4087⟩,⟨Z633,(R u57 Z2078 57),(R (R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64) u188 188),Z633⟩,⟨(R (R (R (R u20 Z977 20) u28 28) u52 52) u148 148),Z2337,Z3613,(R (R (R (R u20 Z977 20) u28 28) u52 52) u148 148)⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R u57 Z2505 57),Z3968,(R (R (R Z1423 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1494 32),(R (R Z2641 u113 113) u123 123),Z3999⟩,⟨(R Z447 u42 42),Z1905,(R u63 Z2814 63),Z4133⟩,⟨(R u71 Z723 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3180 u61 61) u64 64) u190 190),(R u71 Z723 71)⟩,⟨(R Z1079 u150 150),(R u63 Z2388 63),Z3902,(R Z1079 u150 150)⟩⟩,⟨⟨(R Z188 u84 84),(R u65 Z1673 65),(R Z2699 u84 84),Z4022⟩,⟨(R u27 Z493 27),(R u7 Z1965 7),(R (R Z2883 u64 64) u184 184),Z4151⟩,⟨Z792,(R u106 Z2253 106),Z3317,Z792⟩,⟨(R u32 Z1172 32),(R Z2434 u127 127),Z3926,(R u32 Z1172 32)⟩⟩,⟨⟨(R u7 Z296 7),Z1751,Z2760,Z4058⟩,⟨Z565,Z2022,(R u57 Z2947 57),Z565⟩,⟨(R u20 Z905 20),Z2285,Z3386,(R u20 Z905 20)⟩,⟨(R (R Z1292 u28 28) u154 154),Z2482,Z3947,(R (R Z1292 u28 28) u154 154)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z1823 u52 52) u164 164),Z2788,Z4105⟩,⟨(R u6 Z648 6),(R u106 Z2154 106),Z3098,(R u6 Z648 6)⟩,⟨Z1022,(R Z2351 u42 42),Z3690,Z1022⟩,⟨Z1445,(R (R Z2563 u52 52) u178 178),Z3972,Z1445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z1475 u89 89) u94 94),(R (R Z2588 u113 113) u122 122),Z3979⟩,⟨Z368,Z1847,Z2794,Z4110⟩,⟨(R u70 Z668 70),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u125 (R u121 Z3136 121) 125),(R u70 Z668 70)⟩,⟨Z1041,(R u106 Z2361 106),Z3817,Z1041⟩⟩,⟨⟨Z88,(R (R (R Z1583 u91 91) u96 96) u127 127),Z2674,Z4004⟩,⟨(R u106 Z463 106),(R u6 Z1921 6),(R u63 Z2823 63),Z4138⟩,⟨Z739,Z2230,(R u125 Z3192 125),Z739⟩,⟨(R u71 Z1144 71),(R u63 Z2399 63),Z3911,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z273 70),Z1705,(R (R Z2721 u61 61) u181 181),Z4027⟩,⟨(R Z526 u91 91),(R u71 Z1991 71),Z2908,Z4158⟩,⟨(R u20 Z847 20),Z2259,Z3327,(R u20 Z847 20)⟩,⟨(R (R Z1210 u84 84) u96 96),(R (R Z2456 u64 64) u176 176),Z3931,(R (R Z1210 u84 84) u96 96)⟩⟩,⟨⟨(R u71 Z308 71),Z1772,Z2766,Z4080⟩,⟨Z579,Z2034,(R u57 Z2955 57),Z579⟩,⟨(R (R Z945 u84 84) u91 91),(R (R Z2302 u61 61) u173 173),Z3441,(R (R Z945 u84 84) u91 91)⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2487,Z3960,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1485 32),Z2594,Z3987⟩,⟨(R Z391 u137 137),Z1852,Z2804,Z4125⟩,⟨(R u7 Z688 7),(R (R Z2191 u59 59) u171 171),(R u125 (R u121 Z3149 121) 125),(R u7 Z688 7)⟩,⟨Z1057,(R u106 Z2368 106),Z3854,Z1057⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64) u160 160),Z2681,Z4008⟩,⟨Z475,(R u70 Z1944 70),Z2839,Z4143⟩,⟨(R u32 Z751 32),Z2240,Z3302,(R u32 Z751 32)⟩,⟨(R u71 Z1153 71),Z2412,Z3919,(R u71 Z1153 71)⟩⟩,⟨⟨(R u70 Z278 70),(R u106 Z1733 106),Z2753,Z4049⟩,⟨Z534,(R u71 Z2000 71),(R u57 Z2916 57),Z4163⟩,⟨(R u20 Z860 20),(R u106 Z2263 106),Z3375,(R u20 Z860 20)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R Z2461 u64 64) u176 176),Z3935,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u71 Z312 71),Z1789,Z2779,Z4084⟩,⟨(R Z602 u5 5),Z2060,(R (R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64) u188 188),(R Z602 u5 5)⟩,⟨(R (R (R (R u20 Z973 20) u28 28) u52 52) u148 148),Z2331,Z3488,(R (R (R (R u20 Z973 20) u28 28) u52 52) u148 148)⟩,⟨(R (R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59) u155 155),(R u57 Z2497 57),Z3965,(R (R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,Z1491,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3995⟩,⟨Z421,(R Z1874 u5 5),Z2809,Z4129⟩,⟨(R u71 Z714 71),(R (R Z2196 u59 59) u171 171),Z3176,(R u71 Z714 71)⟩,⟨(R u6 Z1074 6),Z2382,Z3897,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u1 Z1653 1),Z2690,Z4016⟩,⟨(R u27 Z484 27),(R u70 Z1950 70),Z2859,Z4148⟩,⟨Z778,(R u106 Z2250 106),(R (R Z3313 u96 96) u127 127),Z778⟩,⟨Z1163,Z2421,Z3923,Z1163⟩⟩,⟨⟨(R u7 Z286 7),Z1747,Z2757,Z4055⟩,⟨(R (R Z553 u28 28) u140 140),Z2011,(R u57 Z2927 57),(R (R Z553 u28 28) u140 140)⟩,⟨(R u20 Z899 20),Z2268,Z3382,(R u20 Z899 20)⟩,⟨(R u57 Z1235 57),Z2469,Z3942,(R u57 Z1235 57)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1799,Z2785,Z4088⟩,⟨(R u6 Z635 6),(R u57 Z2080 57),Z3095,(R u6 Z635 6)⟩,⟨Z1004,Z2339,Z3651,Z1004⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R u57 Z2506 57),Z3969,(R (R (R Z1426 u84 84) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1496 32),(R (R Z2642 u113 113) u123 123),Z4000⟩,⟨(R u106 Z451 106),(R u6 Z1909 6),(R u63 Z2815 63),Z4134⟩,⟨(R u71 Z727 71),(R (R Z2220 u105 105) u123 123),(R (R (R Z3181 u61 61) u64 64) u190 190),(R u71 Z727 71)⟩,⟨(R u70 Z1093 70),Z2389,Z3903,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z190 u84 84),(R u65 Z1679 65),Z2700,Z4023⟩,⟨Z504,(R u7 Z1967 7),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4153⟩,⟨(R u1 Z798 1),Z2254,Z3318,(R u1 Z798 1)⟩,⟨(R u32 (R u20 Z1174 20) 32),Z2435,Z3927,(R u32 (R u20 Z1174 20) 32)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1752,Z2761,Z4059⟩,⟨Z567,Z2023,(R u57 Z2948 57),Z567⟩,⟨(R u27 (R u20 Z907 20) 27),Z2294,Z3390,(R u27 (R u20 Z907 20) 27)⟩,⟨(R (R Z1293 u28 28) u154 154),Z2483,Z3948,(R (R Z1293 u28 28) u154 154)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z1824 u52 52) u164 164),Z2790,Z4106⟩,⟨(R u6 Z651 6),(R u106 Z2158 106),(R (R Z3099 u122 122) u123 123),(R u6 Z651 6)⟩,⟨(R Z1027 u5 5),(R Z2355 u42 42),Z3696,(R Z1027 u5 5)⟩,⟨(R (R (R Z1450 u31 31) u61 61) u157 157),(R (R Z2564 u52 52) u178 178),Z3973,(R (R (R Z1450 u31 31) u61 61) u157 157)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
