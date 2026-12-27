import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144045712428351662) (lf 155655) (lf 155655)) (node (lf 6778363941) (lf 139648178307096) (lf 6778363941) (lf 6778363941)) (lf 35738356244527) (lf 8120901657)) (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 7895918115861830975622) (lf 3227973) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362477613) (lf 3837319124235667931144) (lf 6778806307)) (node (node (lf 2214846491) (lf 12886007872) (lf 2214846491) (lf 2214846491)) (lf 66524816023593) (lf 7449731143) (lf 128108474212521))) (node (node (node (lf 873787397950718084) (lf 17249018089) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724199971) (lf 109963377180726) (lf 30239724199971) (lf 30239724199971)) (lf 96114251527134608856891422) (lf 1117015867454570648)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 138553766936676) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3342685) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 128107668906121) (lf 15369543845)) (node (node (lf 14966579355) (lf 16644104312) (lf 14966579355) (lf 14966579355)) (lf 1116998273120665752) (lf 5436465225) (lf 15973834922))) (node (node (node (lf 9740061028098951421958) (lf 140754468700348) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 126456320278586) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 999920078253801626)) (node (node (lf 10403094675) (lf 3178785) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 1026930679425286276) (lf 9371950412022486253726)) (node (node (lf 120407060603027) (lf 1089543) (lf 120407060603027) (lf 120407060603027)) (lf 34638307680295) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 106113677910169) (lf 13422960712) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 745555) (lf 1024077))) (node (node (node (lf 1679505) (lf 141304359002361) (lf 1679505) (lf 1679505)) (node (lf 92919941079177) (lf 119860189937736) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421881) (lf 68725987057693)) (node (node (lf 30238247673875) (lf 3309867) (lf 30238247673875) (lf 30238247673875)) (lf 11879702695) (lf 127008023060679) (lf 141302345490641)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 4362543159) (lf 761933) (lf 7047258153)) (node (node (lf 2886000675) (lf 16912621692) (lf 2886000675) (lf 2886000675)) (lf 8389107741) (lf 50583441014804) (lf 69826438324303)))) (node (node (node (node (lf 548883) (lf 860241) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 109962437656616) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211743) (lf 66526426767385)) (node (node (lf 1695889) (lf 3260675) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 136354072559706) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1597507) (lf 69825498701903)) (node (node (lf 48930482233367) (lf 3227975) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783085) (lf 128106595147973) (lf 7181459523)) (node (node (lf 2080595991) (lf 1753223) (lf 2080595991) (lf 2080595991)) (lf 106115288719513) (lf 14966989007) (lf 1049465172316979368))) (node (node (node (lf 1613957) (lf 16712016057) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 125356540198966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405487) (lf 52233044189211)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 138553901154406) (lf 4094009387) (lf 4094009387)) (lf 6778560579) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4094058533) (lf 8560262138234951729288) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 17046757502) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 6510223437) (lf 876645))) (node (node (node (lf 6198790635083801870468) (lf 8523726910) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 139650460008506) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 6510321755)) (node (node (lf 1677893651) (lf 3178789) (lf 1677893651) (lf 1677893651)) (lf 3288719403) (lf 56629748359235) (lf 53332690051105)) (node (node (lf 120409073901723) (lf 10201636888) (lf 120409073901723) (lf 120409073901723)) (lf 279253966913945622) (lf 129207314800843) (lf 1908841)) (node (node (lf 123705863938201) (lf 14630920282) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 6107586579) (lf 1957999))) (node (node (node (lf 1417373) (lf 141304358969537) (lf 1417373) (lf 1417373)) (node (lf 128105521160359) (lf 128656283091016) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 123709890977997)) (node (node (lf 10256632915856606773254) (lf 3309873) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819226795) (lf 127008023109831) (lf 123709890896033)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 35737953558569) (lf 14027432133) (lf 8121032777)) (node (node (lf 3615787041520735256611) (lf 100065759117336) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472891) (lf 122609976533143) (lf 110621361574202983892762670)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 125355600674856) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 34638576148527) (lf 136903762043081)) (node (node (lf 1433759) (lf 3178761) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 126458870415456) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 12913153249393756454942)) (node (node (lf 3246879176145877762056) (lf 3162443) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 864788446912544912) (lf 114912455614601) (lf 6778806341)) (node (node (lf 6375596055) (lf 15033491552) (lf 6375596055) (lf 6375596055)) (lf 136901614297241) (lf 16040714443) (lf 7449960491))) (node (node (node (lf 319495) (lf 1153058409375531192) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 138550679928886) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 423388398255423514)) (node (node (lf 3422724115) (lf 3162391) (lf 3422724115) (lf 3422724115)) (node (lf 401453) (lf 139653681234026) (lf 401453) (lf 401453)) (lf 6778626117) (lf 140202699612319)) (node (node (lf 50031738740763) (lf 3195245) (lf 50031738740763) (lf 50031738740763)) (lf 4093943829) (lf 58829979623499) (lf 468430992672604198)) (node (node (lf 53330676293663) (lf 11275477032) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 123709085573325) (lf 8389484645))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 123158187999296) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 6241869901)) (node (node (lf 1946361877) (lf 3162407) (lf 1946361877) (lf 1946361877)) (lf 3154468903) (lf 98531217785703672605851654) (lf 53332555735073)) (node (node (lf 1286173) (lf 12885991488) (lf 1286173) (lf 1286173)) (lf 101717107859607) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 8264866511433774596240) (lf 15302008932) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860077) (lf 5570600981) (lf 8523735143))) (node (node (node (lf 253969) (lf 141304224555201) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 14631485530) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728441) (lf 139103053766813)) (node (node (lf 100615985504407) (lf 3309885) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 66524279136281) (lf 1695823) (lf 136904835916005)) (node (node (lf 93469629776035) (lf 14362542104) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 999917878962077846) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 2040037) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 138549740404776) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 123709622395033)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 139653010145376) (lf 129205167055019) (lf 129205167055019)) (lf 13356277955) (lf 123710025195727)) (node (node (lf 119307817394327) (lf 3178833) (lf 119307817394327) (lf 119307817394327)) (lf 417827) (lf 128107668906181) (lf 468429893160960036)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 8781650092566125297862) (lf 61030076801067))) (node (node (node (lf 1368199) (lf 17249050845) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 14362820666) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 122610245001371)) (node (node (lf 3422773267) (lf 3162395) (lf 3422773267) (lf 3422773267)) (lf 11879686315) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 10404369013426501148690) (lf 3342703) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 32988704571412) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 53330676293657) (lf 12483436602) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637210) (lf 941365585509941392) (lf 8389484589))) (node (node (node (lf 630829) (lf 140754603065534) (lf 630829) (lf 630829)) (node (lf 3837174995301750325284) (lf 136352327729216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 6510321741)) (node (node (lf 86321931657363) (lf 3162411) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 118210990497987) (lf 436900846807679008)) (node (node (lf 6241361947) (lf 15033475168) (lf 6241361947) (lf 6241361947)) (lf 101167352037526) (lf 5436448837) (lf 66527500755017)) (node (node (lf 2617548835) (lf 15704662122) (lf 2617548835) (lf 2617548835)) (lf 8389140541) (lf 50583441129540) (lf 8523735087))) (node (node (node (lf 385031) (lf 1157564759124213952) (lf 385031) (lf 385031)) (node (lf 8560081976655523119240) (lf 15705227370) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 1008927827197264028)) (node (node (lf 118208171532435) (lf 3277119) (lf 118208171532435) (lf 118208171532435)) (lf 3288719401) (lf 48933703852103) (lf 9445746396616225063072)) (node (node (lf 14832345237) (lf 12214919222) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 7449747535) (lf 136904835915945)) (node (node (lf 6778298403) (lf 126454038577176) (lf 6778298403) (lf 6778298403)) (lf 1135011022429847708) (lf 8120967257) (lf 1144045712696983758))))) (node (node (node (node (node (lf 286727) (lf 909417) (lf 286727) (lf 286727)) (node (lf 10773348923201055662114) (lf 100066832859176) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356244511) (lf 66526963769417)) (node (node (lf 9961593105864873607174) (lf 3195139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438613270563) (lf 125358956118106) (lf 32438613270563) (lf 32438613270563)) (lf 9445602264933595480224) (lf 53332690034767)) (node (node (lf 7896026205551422750854) (lf 3342661) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362477609) (lf 3837319128084159971336) (lf 7181492323)) (node (node (lf 2214846487) (lf 13422362631) (lf 2214846487) (lf 2214846487)) (lf 66524816023577) (lf 7449862223) (lf 136904835670185))) (node (node (node (lf 1122437) (lf 17249018073) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 14362787894) (lf 56628003266595) (lf 56628003266595)) (lf 96114251527134608856825886) (lf 1117015867454455960)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 139653278580836) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4899512387) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3162463) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 8560262142083443769540) (lf 127558718357668)) (node (node (lf 12819095703) (lf 16912449543) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 6510223439) (lf 130857655943338))) (node (node (node (lf 9740205143287027277830) (lf 2089087) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 6715398561535624495238) (lf 128655343566906) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 120960977551514)) (node (node (lf 10403111059) (lf 3211553) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 1026932878448541828) (lf 1843297)) (node (node (lf 120409073885339) (lf 1106053) (lf 120409073885339) (lf 120409073885339)) (lf 30239992635415) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 123705863954585) (lf 1753105) (lf 123705863954585) (lf 123705863954585)) (lf 4362575931) (lf 680003) (lf 1024045))) (node (node (node (lf 1286277) (lf 141304359002337) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 123158724870216) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 8389369933)) (node (node (lf 30238650343447) (lf 3178801) (lf 30238650343447) (lf 30238650343447)) (lf 12819243183) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 6241361941) (lf 16912523388) (lf 6241361941) (lf 6241361941)) (lf 3825655849) (lf 14027432139) (lf 66527500738633)) (node (node (lf 3422871587) (lf 17046683665) (lf 3422871587) (lf 3422871587)) (lf 95509714830349899919622172) (lf 122610110881991) (lf 69826438324271)))) (node (node (node (node (lf 548899) (lf 663601) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 14362673192) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956087) (lf 123709622509769)) (node (node (lf 1302663) (lf 3293443) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 138553095848026) (lf 102816082665643) (lf 102816082665643)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 3246879176145877778452) (lf 3260743) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 106114751783081) (lf 110514274869385) (lf 7181459491)) (node (node (lf 4228112411) (lf 14630469639) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 16040730831) (lf 1117020816129196200))) (node (node (node (lf 1105927) (lf 16711884985) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 126456051843126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 423388948615282762)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 368683) (lf 139653412798566) (lf 368683) (lf 368683)) (lf 5167980613) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3342687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4094058517) (lf 8560262142083443769480) (lf 495453140528414790)) (node (node (lf 1318945) (lf 10200743953) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 6510223433) (lf 1024107))) (node (node (node (lf 7379382255801213173892) (lf 8523595838) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 109964048269376) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 53332555817037)) (node (node (lf 1677893651) (lf 3195173) (lf 1677893651) (lf 1677893651)) (lf 3288719399) (lf 56630151028807) (lf 53332690018385)) (node (node (lf 120409073868947) (lf 11275378728) (lf 120409073868947) (lf 120409073868947)) (lf 252231819058266134) (lf 129207314768067) (lf 7047274597)) (node (node (lf 123708011454621) (lf 15033171985) (lf 123708011454621) (lf 123708011454621)) (lf 4094124077) (lf 5973368853) (lf 7449960551))) (node (node (node (lf 1679517) (lf 141304358772929) (lf 1679517) (lf 1679517)) (node (lf 128104447402121) (lf 136352864600136) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744817) (lf 139103322218715)) (node (node (lf 87421443301523) (lf 3178813) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 7896134315035445444742) (lf 141302345441489)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 35737953558553) (lf 14832771277) (lf 8121032745)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 122060287959238) (lf 140203773485287)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 1026915284316102788) (lf 126455112319016) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 34638576148511) (lf 119311441666201)) (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 128657893703776) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 12913288357932668928030)) (node (node (lf 88520954929301) (lf 3195211) (lf 88520954929301) (lf 88520954929301)) (lf 864788446912512144) (lf 128107668906183) (lf 6778806309)) (node (node (lf 6375858207) (lf 15301640199) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 14966972615) (lf 7181459531))) (node (node (node (lf 581639) (lf 2072701) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117047) (lf 122610379350219)) (node (node (lf 5570207763) (lf 3211543) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 138555109113976) (lf 4094009381) (lf 4094009381)) (lf 11953940561512800755778) (lf 140202699579599)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (lf 32989107339300) (lf 58829979607107) (lf 495453140528185382)) (node (node (lf 35736342732825) (lf 12214255633) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 123709085573321) (lf 7181475917))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 26940786647049) (lf 125357211287616) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260897) (lf 8389369947)) (node (node (lf 1946361877) (lf 3211559) (lf 1946361877) (lf 1946361877)) (lf 4228243499) (lf 12027736546106405347334) (lf 436900847076180048)) (node (node (lf 2214830107) (lf 13422862408) (lf 2214830107) (lf 2214830107)) (lf 105015642742935) (lf 1679437) (lf 8121032807)) (node (node (lf 8265006124671624773776) (lf 15435874321) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860061) (lf 6241853461) (lf 7449927759))) (node (node (node (lf 385041) (lf 141303956119745) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 15034138720) (lf 128104984289417) (lf 128104984289417)) (lf 106115557105825) (lf 139103322218701)) (node (node (lf 118208171548823) (lf 3162431) (lf 118208171548823) (lf 118208171548823)) (lf 8781505959783715651750) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 12684894365) (lf 11274616839) (lf 12684894365) (lf 12684894365)) (lf 4362543145) (lf 5436465227) (lf 128108608659657)) (node (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 864795044787617948) (lf 122060220711062) (lf 140203773485231)))) (node (node (node (node (lf 1335443) (lf 2072805) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 139649252048936) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672815) (lf 136904298930329)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 126459138850916) (lf 129205167022243) (lf 129205167022243)) (lf 13624713411) (lf 140202833862875)) (node (node (lf 119307280507017) (lf 3211601) (lf 119307280507017) (lf 119307280507017)) (lf 417811) (lf 128106595131529) (lf 15638241477)) (node (node (lf 14966595743) (lf 15704342535) (lf 14966595743) (lf 14966595743)) (lf 1116998273120780456) (lf 1712209) (lf 495454789460115498))) (node (node (node (lf 1630343) (lf 17249050813) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 119859250413626) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 122060556427466)) (node (node (lf 5570256915) (lf 3195163) (lf 5570256915) (lf 5570256915)) (lf 11611234469) (lf 125907840344261) (lf 9371954918371161194654)) (node (node (lf 102815008792731) (lf 3252619) (lf 102815008792731) (lf 102815008792731)) (lf 32989107224596) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 87045020344130017658339344) (lf 12885426193) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 1008921229322190992) (lf 1024101))) (node (node (node (lf 1207006484530167824) (lf 140754602934462) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 3837174991453258285064) (lf 138551351017536) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666468384) (lf 8389402717)) (node (node (lf 85771907383428) (lf 3195179) (lf 85771907383428) (lf 85771907383428)) (lf 7449600047) (lf 127007083520195) (lf 436899747296051232)) (node (node (lf 2214830101) (lf 15301910628) (lf 2214830101) (lf 2214830101)) (lf 855785096552431766) (lf 663629) (lf 66527500754985)) (node (node (lf 2885984291) (lf 16643981329) (lf 2885984291) (lf 2885984291)) (lf 68723839311917) (lf 50583441129492) (lf 69826438324327))) (node (node (node (lf 647175) (lf 1157564758855778496) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 16644751480) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197630113) (lf 1135030266232520860)) (node (node (lf 118209782145171) (lf 3309887) (lf 118209782145171) (lf 118209782145171)) (lf 4362477615) (lf 44535120453641) (lf 6913040483)) (node (node (lf 14832607389) (lf 12482723847) (lf 14832607389) (lf 14832607389)) (lf 8120639529) (lf 6375989323) (lf 128108608430249)) (node (node (lf 3020234789) (lf 128653061865496) (lf 3020234789) (lf 3020234789)) (lf 1135012671898615964) (lf 6510288921) (lf 1144045712696983726))))) (node (node (node (node (node (lf 548871) (lf 909393) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 102265856147496) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 126458467762266) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 69825498701915)) (node (node (lf 1253401) (lf 3162439) (lf 1253401) (lf 1253401)) (lf 91880723694654925561987088) (lf 3837319128084159954952) (lf 6913024067)) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (lf 66524279021593) (lf 14027448523) (lf 1117020816129425608))) (node (node (node (lf 1220741) (lf 17249018041) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 96114251522628260181950494) (lf 1794139)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 128658296356966) (lf 1417261) (lf 1417261)) (lf 55530236715075) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3211615) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 14966579351) (lf 16912539772) (lf 14966579351) (lf 14966579351)) (lf 34638710399019) (lf 53331750395977) (lf 15772237994))) (node (node (node (lf 9740205152083120300038) (lf 69826438225983) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8486285992611741450374) (lf 136351925076026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 122060489179290)) (node (node (lf 84672462880915) (lf 3244321) (lf 84672462880915) (lf 84672462880915)) (lf 846773498580123812) (lf 1026932878649892996) (lf 53332690051161)) (node (node (lf 102815008776339) (lf 1089553) (lf 102815008776339) (lf 102815008776339)) (lf 34638307581975) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 123708011454623) (lf 1753233) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 679955) (lf 8389435437))) (node (node (node (lf 1417349) (lf 141304359002305) (lf 1417349) (lf 1417349)) (node (lf 97318121824393) (lf 125357748158536) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744829) (lf 8389369885)) (node (node (lf 30238650327059) (lf 3211569) (lf 30238650327059) (lf 30238650327059)) (lf 16040468655) (lf 127007486173379) (lf 141302345474265)) (node (node (lf 6241624093) (lf 17046741118) (lf 6241624093) (lf 6241624093)) (lf 3825655833) (lf 13758980293) (lf 66527500738601)) (node (node (lf 6644097059) (lf 17046839422) (lf 6644097059) (lf 6644097059)) (lf 106115557187757) (lf 122610110881943) (lf 69826438291535)))) (node (node (node (node (lf 1161964990027153414) (lf 60480119504944) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 774711505958748292) (lf 119858042454056) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956079) (lf 136904298930391)) (node (node (lf 1433735) (lf 3326211) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 139652607492186) (lf 129204361732267) (lf 129204361732267)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 3246879172297385738248) (lf 3293511) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 106114751766697) (lf 119311039013063) (lf 106993846205060452603936802)) (node (node (lf 6375596059) (lf 14630838362) (lf 6375596059) (lf 6375596059)) (lf 101717107875993) (lf 13893198023) (lf 1117020815994978472))) (node (node (node (lf 73735) (lf 141303956185305) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 128655075131446) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117051) (lf 423388948615282714)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 136355146301546) (lf 3288703013) (lf 3288703013)) (lf 55530505183301) (lf 122610245099679)) (node (node (lf 1269787) (lf 3195235) (lf 1269787) (lf 1269787)) (lf 3422855189) (lf 8560262142083443753096) (lf 495453140528414758)) (node (node (lf 35736342749209) (lf 10201735192) (lf 35736342749209) (lf 35736342749209)) (lf 270248416591036442) (lf 101553310987325458780586000) (lf 876621))) (node (node (node (lf 7379454313395251101828) (lf 69826371108926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 14362869824) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 68725987057755)) (node (node (lf 1946329107) (lf 3227941) (lf 1946329107) (lf 1946329107)) (lf 4228259887) (lf 56630151012419) (lf 53332690018337)) (node (node (lf 837756402579759250) (lf 12214902838) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913847318) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 123708011454617) (lf 15033573472) (lf 123708011454617) (lf 123708011454617)) (lf 4094124061) (lf 6241804357) (lf 8523735147))) (node (node (node (lf 1679533) (lf 141304224751841) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 138551887888456) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744801) (lf 123709890977949)) (node (node (lf 100615582834835) (lf 3195197) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 8486430125394151096454) (lf 141302345375905)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 66524816023607) (lf 14832738501) (lf 7047028777)) (node (node (lf 11476967587) (lf 105563317338136) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 122060287959190) (lf 131407411994831)))) (node (node (node (node (lf 1204359) (lf 6577340466) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 69823216705591) (lf 136903762043033)) (node (node (lf 1695919) (lf 3227913) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 136354475212896) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 12913288357382577569822)) (node (node (lf 88520954929289) (lf 3260747) (lf 88520954929289) (lf 88520954929289)) (lf 450611) (lf 128106595147913) (lf 55531981545509)) (node (node (lf 10805829787) (lf 15301927012) (lf 10805829787) (lf 10805829787)) (lf 136902151184553) (lf 16040714439) (lf 7181459499))) (node (node (node (lf 1122439) (lf 8389369917) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 105565599039546) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 122610379350171)) (node (node (lf 1812127763) (lf 3227927) (lf 1812127763) (lf 1812127763)) (node (lf 368677) (lf 139654620758136) (lf 368677) (lf 368677)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 32989107339284) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 53328528777241) (lf 12215001142) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 123709085556937) (lf 7181475885))) (node (node (node (lf 368669) (lf 140203773386943) (lf 368669) (lf 368669)) (node (lf 57727649128485) (lf 126456722931776) (lf 57727649128485) (lf 57727649128485)) (lf 35738356162593) (lf 6241869853)) (node (node (lf 204821) (lf 3227943) (lf 204821) (lf 204821)) (lf 7449468971) (lf 12027736546106338197510) (lf 436900847076180000)) (node (node (lf 1946378261) (lf 1753221) (lf 1946378261) (lf 1946378261)) (lf 104465954168998) (lf 5167996997) (lf 7047274569)) (node (node (lf 8265006124671624741008) (lf 15436226662) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362575917) (lf 5973254165) (lf 7449927727))) (node (node (node (lf 647185) (lf 1157564759124410592) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 15302574180) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 139103322218653)) (node (node (lf 118209782161559) (lf 3211583) (lf 118209782161559) (lf 118209782161559)) (lf 1450033) (lf 44535120453701) (lf 9445746397716005126304)) (node (node (lf 14832378013) (lf 11275395112) (lf 14832378013) (lf 14832378013)) (lf 4362543129) (lf 5436465223) (lf 128108608659625)) (node (node (lf 2751766563) (lf 123155503644696) (lf 2751766563) (lf 2751766563)) (lf 1135012671898730668) (lf 1777753) (lf 140203773452495)))) (node (node (node (node (lf 1597587) (lf 16913465572) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 136903761928345)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 128658162139236) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (lf 3959873587) (lf 128107668971721) (lf 15638241445)) (node (node (lf 10671579287) (lf 15704580202) (lf 10671579287) (lf 10671579287)) (lf 1116998273120780440) (lf 53331750412365) (lf 131407411765419))) (node (node (node (lf 1122313) (lf 141304224522429) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 999920078253801626)) (node (node (lf 3025491222364862709779) (lf 3244315) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12684992683) (lf 918844288368394372) (lf 9371954918371161129118)) (node (node (lf 120407194837147) (lf 3187075) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 129206509478091) (lf 130857454854342)) (node (node (lf 87046200935750735069642768) (lf 12886089792) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103366643761306) (lf 1008921229322158224) (lf 827469))) (node (node (node (lf 1286289) (lf 1153061708313116862) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325256) (lf 139650862661696) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064398032928) (lf 6510321693)) (node (node (lf 85772108734596) (lf 3244331) (lf 85772108734596) (lf 85772108734596)) (lf 4058562945784431853606) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 4093911069) (lf 15436128358) (lf 4093911069) (lf 4093911069)) (lf 104465886920854) (lf 6241755205) (lf 8121032805)) (node (node (lf 3422855203) (lf 16644186232) (lf 3422855203) (lf 3422855203)) (lf 68723839311901) (lf 48384015106068) (lf 61030076833871))) (node (node (node (lf 385055) (lf 1157563659344150720) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 16913186940) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 1135028616763637916)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (lf 35737416605737) (lf 3837319128084159971396) (lf 7181475939)) (node (node (lf 8117414157133615939732) (lf 12483354682) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639513) (lf 7449731147) (lf 136904835899593)) (node (node (lf 55528357437477) (lf 136349643374616) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 8120901705) (lf 1076488969238724782))))) (node (node (node (node (node (lf 286739) (lf 909361) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 105564391079976) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211759) (lf 66526963769369)) (node (node (lf 1433745) (lf 3227907) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 128657491050586) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 53332690034719)) (node (node (lf 18143619768329) (lf 3211591) (lf 18143619768329) (lf 18143619768329)) (lf 97318524526761) (lf 119310502125765) (lf 6913024035)) (node (node (lf 6375612447) (lf 1753095) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 14027448519) (lf 1117020816129425576))) (node (node (node (lf 1351813) (lf 16712016089) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 123157516910646) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 52233044189259)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 136354877866086) (lf 3020251173) (lf 3020251173)) (lf 5167947843) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3277151) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825623061) (lf 8560226109437932765320) (lf 56631493189671)) (node (node (lf 14966841503) (lf 17046683655) (lf 14966841503) (lf 14966841503)) (lf 2287666513556575436826) (lf 5436448841) (lf 130857655943338))) (node (node (node (lf 110512261243017) (lf 8523726942) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447494) (lf 138550948364346) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084410014100092207262) (lf 1810525)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (lf 1433647) (lf 1630279) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 1187973) (lf 120407194820755) (lf 120407194820755)) (lf 279253966913945638) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 106113677893785) (lf 14630469649) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 6107586627) (lf 13429788190295175299116))) (node (node (node (lf 1679493) (lf 141304358969569) (lf 1679493) (lf 1679493)) (node (lf 128104984289447) (lf 126457259802696) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 105181121531399715726917660)) (node (node (lf 10256524826167014998022) (lf 3244337) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11745452199) (lf 127008023044291) (lf 123709890961569)) (node (node (lf 3394471143134332141588) (lf 139271) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 8120639543) (lf 14832738507) (lf 57731139051561)) (node (node (lf 6644129827) (lf 92369177608216) (lf 6644129827) (lf 6644129827)) (lf 106115557187741) (lf 119311441649815) (lf 69826438291503)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 1026913085091496068) (lf 123156577386536) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 69823350956063) (lf 123709622509721)) (node (node (lf 1695879) (lf 3350935) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 125359358771296) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 3246879176145877778440) (lf 3342663) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 797232803100295312) (lf 128107132035271) (lf 1876069)) (node (node (lf 4228112407) (lf 15033171975) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 14966972619) (lf 1925227))) (node (node (node (lf 188423) (lf 141303956185273) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 136351656640566) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 414381199000682522)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 138554169589866) (lf 4094042157) (lf 4094042157)) (lf 6778593349) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3309923) (lf 50031738724379) (lf 50031738724379)) (lf 3825508373) (lf 1663051) (lf 4058752127208773959718)) (node (node (lf 53328528793625) (lf 11274616849) (lf 53328528793625) (lf 53328528793625)) (lf 279255615845777434) (lf 114912858317001) (lf 876589))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 119859653066816) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 53332555816989)) (node (node (lf 172051) (lf 3309861) (lf 172051) (lf 172051)) (lf 7449485359) (lf 12027628456416746422278) (lf 53332689952801)) (node (node (lf 981871590655615122) (lf 12483338298) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253416822489110) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 7084274890716363292816) (lf 15301640209) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8389107771) (lf 6241804309) (lf 7449960527))) (node (node (node (lf 918828892453732484) (lf 141304224751809) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 139651399532616) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171377) (lf 139103053766861)) (node (node (lf 118207768879251) (lf 3277117) (lf 118207768879251) (lf 118207768879251)) (lf 16040452263) (lf 8486466157489772093574) (lf 9445746397716005191888)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 990906280989769924) (lf 66527500509225)) (node (node (lf 11476983971) (lf 109961363914776) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 118761685827734) (lf 131407411994799)))) (node (node (node (node (lf 1335431) (lf 2072825) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 136350717116456) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705583) (lf 136904298930377)) (node (node (lf 927837191354318982) (lf 3260681) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 138553498501216) (lf 129204361715875) (lf 129204361715875)) (lf 3615931174303144902723) (lf 123710025195735)) (node (node (lf 101715631349911) (lf 3342667) (lf 101715631349911) (lf 101715631349911)) (lf 483379) (lf 128107132035269) (lf 6778560549)) (node (node (lf 10805829783) (lf 15435874311) (lf 10805829783) (lf 10805829783)) (lf 136902151184537) (lf 16040845519) (lf 61030076801099))) (node (node (node (lf 1237127) (lf 8389361724) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 109963645616186) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 121510733373595)) (node (node (lf 5570224147) (lf 3277079) (lf 5570224147) (lf 5570224147)) (node (lf 499757) (lf 139654889193596) (lf 499757) (lf 499757)) (lf 125907571876035) (lf 9371954918371161194702)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30789681315860) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 53330676293661) (lf 12482723857) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637226) (lf 8265082710607389065360) (lf 8389484621))) (node (node (node (lf 630813) (lf 140754603065566) (lf 630813) (lf 630813)) (node (lf 2066251531580122365960) (lf 128655746220096) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533936) (lf 68725718605853)) (node (node (lf 237589) (lf 3309863) (lf 237589) (lf 237589)) (lf 4228243495) (lf 113812943986883) (lf 436900847076114464)) (node (node (lf 4093878299) (lf 14630821978) (lf 4093878299) (lf 4093878299)) (lf 104465954168982) (lf 630859) (lf 7047274537)) (node (node (lf 1335331) (lf 15704342545) (lf 1335331) (lf 1335331)) (lf 4362575901) (lf 6241689621) (lf 8523735119))) (node (node (node (lf 253959) (lf 1157564759124410560) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 15436791910) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 1135030266232520908)) (node (node (lf 100615985488019) (lf 3244351) (lf 100615985488019) (lf 100615985488019)) (lf 35737416622121) (lf 40136939708425) (lf 9445746397715736690848)) (node (node (lf 12684861589) (lf 12214255623) (lf 12684861589) (lf 12684861589)) (lf 8120705081) (lf 6376005711) (lf 136904835915977)) (node (node (lf 55528088969251) (lf 125354526933016) (lf 55528088969251) (lf 55528088969251)) (lf 1135012671898730652) (lf 6510288969) (lf 140203773452463)))) (node (node (node (node (lf 1597603) (lf 2039929) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 105565330604086) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 1117015867454570696)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 136354743648356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 111063963566275) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3277149) (lf 119309428007061) (lf 119309428007061)) (lf 3691405347) (lf 128107132035209) (lf 128108474179749)) (node (node (lf 12819095707) (lf 16643981319) (lf 12819095707) (lf 12819095707)) (lf 1116994424628641944) (lf 53331750412361) (lf 15973834954))) (node (node (node (lf 40134926082057) (lf 16980353213) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 125356808634426) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 122060556427418)) (node (node (lf 10134659219) (lf 3277083) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 8412634141899923931268) (lf 9371954918370892693662)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (lf 34638441930791) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 87046201075363972919820304) (lf 13422362641) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466155389082) (lf 1008921229187940496) (lf 827437))) (node (node (node (lf 1417361) (lf 140203706269886) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750308872) (lf 14362935368) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292766964886405152) (lf 68725987057741)) (node (node (lf 1237015) (lf 3260715) (lf 1237015) (lf 1237015)) (lf 11879702699) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 6241394717) (lf 15704563818) (lf 6241394717) (lf 6241394717)) (lf 1515577) (lf 630853) (lf 7047258185)) (node (node (lf 6644080675) (lf 16912449553) (lf 6644080675) (lf 6644080675)) (lf 8389107757) (lf 50583038361620) (lf 61030076833839))) (node (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 17047404670) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 1135030266232406172)) (node (node (lf 6715326495144419672198) (lf 3178821) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288703017) (lf 3246987285079943315464) (lf 6778806339)) (node (node (lf 1302559) (lf 12885426183) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 6375989319) (lf 136904835899561)) (node (node (lf 6778331173) (lf 138548666662936) (lf 6778331173) (lf 6778331173)) (lf 35738356244535) (lf 5973286937) (lf 1144045712696787118))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27944de89c51946212404480610fa231444ea8ca50a9932ce3958cb1898e17aa657cc850bd932b63a58ba4995708cc39f4ca98fa21caa653c7c91091312e1fe84051895319605480a30e921d4c632852a99470ff46514ca589ce17aa651c08500ba10144dc83b9029e030c2f64ca18a5e1e7a64fc5ab09f932762fe85d8992f218c37b4c8d939201740308647191a2714305867d1382170464b8c5c993712842ec4c99880a212264bc5f5187132563f58c0299271f444234bf586be2fd2454c8a9010532462578c5c991f1c2c40a4c8d80ba018433c4c8b90ca2f42644c0a7014a0ff41ff84851379321e00e814b185d321606f834899071e742a74c8183fe26c263fc3fd085a30ac4dc4c7d93aa087c1a54c7b90021e7a63cc3c108f931de1fe884a98eb109c4dc4c73814a028c07a839102512fc605380a510ca2fc2638c7cb0e061caa637c5ab0c061b4a636c3150665310e3038c4298d712842924c5380c201744e28c530d421aac33c4c6983fe1c62629c9e518a6018402e86790c661a0461a89d918cf2f243cf4c6589c2275259cc4cf1672020a631c0d5066d31862fb85ab0da5317e0ff833298a7314c4f24c5d9036274262dcc551359316605280a318af03d41c4812898ab18045f94c4f814a028c1af837d189d314e4e286971392170434086470c56211c2978c518f921f343cf89d8989f26b4626c0f50251312e1dc89b898930f0c1d54c4781aa26b2622c0a501460d7c1c181291359310e0dc86d4988307fc19b4c3f83fe0cea61ec30304b930ee40b89dc987312bc2ec4c378f921caa61ac7cd108d30ce11f8746986308fc3a14c2f8a9e1912616c7db0e552d362578b4c98570c741a44c29814e028c11c8274984f1f6c3964c258d0218ea611c3ff06910c9619288149843177432e8c1f8b8617145744c1d84a6044260dc3150695306627b810c982f06cc068810a910724fc4414c158152028c3bd8b0189c2149a442c88509522c0257dcafb0105304e15982ad08bd304618a83488a6b1e6c2ab8534981f1f6c5e14c0d8362102422e4bf5814e02941bb836717ea26f2605c0d1066930261e18458980f25a404c80e101c62b4a602c377062e0f0c1994c038f522762600c23906b9226644c805a97df27645f7881b0f5227425ffc0a7014a0d7c1b3847d084e26d25fec3c1106d2fee1e7883697f310b42414aef87fa0eda440c88115dd2fde2e08bf297df2fbc4f04bf597e226d25f9c0d50bb52fc6219848497df1eac4ec4bed87b220da5f5c0d50669244649e891087ef126c2b284c287eb0fdc03483f497d30e1c5f3c23904f92d3e1f88b4e97cb08f43a14be3870e0d525f0c4e114d52f7e0e586750de52f762b684bc97b715b42614bd986f200fc0884bd78bda14342f94bd5832e068c2414aff8ce22bfa5e9c4e3093d2f46219885a979f0e4c0e68128979b137c39e4bcb8d3e13742f84bc98f92211a5e3c2150e8d2f1610a83469787102c4244bc1842a0d625dfc40b10952ef6041841f11f322ac49b88f89777085439948ed927e23b25c5c5771715248e49e8922915f0c2c23e488f8106223c4574bb9879e0eaa5dbc5ab0db12ed624c84ec976716ac5d8c6810db12ebe0a583be975b1f944234bab8d1221325d4c4e10bdd2e9e37d8814974b1f445d1c6fb0e552e8637d87d1173f1d2c3964b9d884e0d5a5cdc2390e7d2e6621e83b8972f1acc5cac7f510ad2e4e270873c97231f9c4244b8f85da025a5c6c6890db22e2e2bc884697131a044234b878c1617b25c2c6970bd92e0e17583be970313842f84b7f863a0d1a45cc93d11712df6340884a96f7201c22e4b798c1a17b25bbc84b0b0621225bac6ab0c7d2dce350885a96e3020c09b88a7117724fc45d4b6f853a1e825b6c7d7108d2dae403845696d31d4c5b3c7030e592d961e4883696c71aa42a4864496c30fa41dc4b5f862e0cda5aec23906b12d6e18a833696b31a144254b5788660d5a5aac6ad0be52d4e1c7835896a3152c3224b4f87de01ba5a6c5ab0a092d2e26385f296931f444244b478d5617ca5a2c64d106d2d0e265872a96831c0c5944b3f87fa0d7246ac93b11a92cf640985dc967713843a14b399152242649d8908966f1c0c40a4b35898e1caa599c5c10bb92cc645f88df926e237a597c317079e0cca596c31506c60cda595c4af0e312ca62e08814964316545904b278fee165404b4b2585361e9a591c2330ef21d0a590c2f1012d2c7e2a5829b00412c7610f872c96370a2c1dd4b1981aa27d258bc13b07712c5640d8a8e9627110435a885e9623031c19b4b0f82de0ee2584c89916112c360a5863e9617087c1a34b098f7e016a583c83910ad2c162fa85eb15792c0e42a83b89603220c0064ae7801a08045734aff8cde01ba57ec5910f492bee4538af980b62bde442889a95eb1f2c3964af38f522a4a578c881019e2bbe43f800c95db152c3d24aeb81ae2ba60068ae780b621fc49e889895cb1524571c6af0c752b8620a884895bf13842f54add895e298a56dc4d715b3151424f4ad79072216a56ac85710be20e41da863e95a708941138ad1801a020c441893f114d2b3e4538082959b031c0624acb89361e7a564c38d02512b1e07a85ee958b08e43a14ac386ce0ddc50f4ac1957e2a7c3a58aa6957f1d743a98a9a957b29ec55dc5f914e52ae60a6800f00dd) (q (ReplayFast.packedGroup 6 0x74a124c0390491091601c8244898700a426144bf805212fa262c029098908460138210841f009c107420d804e0832688c0a51a2134ce0128d3299bf159466f43f780520fda6c1c60d0bd521fe37d87050e0e0034101887f127a23226c0c2b9062135fe0dc837508b135f60bd867f00da0fea6bdc047025135e627487469aef15243cf4d75978a1cfa6b9c5491ae31fb43cf4d6f89c217ca6b6c0470255229e0b484809137356c3f08083114e24fc44d87b90f6e016a6b5c4b7093d35a60d083b88dd31ba44204d6785260eda6b2c163106d229645280829ac71a6c42d4d618d02216a6afc1ab0db5357615a83329ab719846acc3e1106d355e16d82d9068d355620e8d538d16212a068c0d107c20cd26a8c31506ce353e1f088371a9b058c19a4d4b8b1a1e7a450c05b125222826a4c1790de1351e31185ec9a8b037c1a54d438d2e17aa441c8830019350639980df098e17c257bc30500b62bdc47249019276240269fc2cd05960d1a69ec299076d34ee0f987229a730f041db4d378782031c19a4d358f0618744184d33818205ac06d4d3183da0842697c047024134b60d5847c9a570fa443a4d2983de0eda693c4c70e7934963e4885e9a4716242f54d21844a1c1c39648f98fa61f5404188f90845347e3c18611106134763ed88469a371a144234d1985360eda68bc19d0771345634085ea9a271aac42f4d11832a05a40e84d0f90e634363c188309a17151c3cf4d0985ce1e82482c93d1209341e11c83549a0b0c7420a83aa9a072b844248d01880a287a67fc23f06b933f6330883702ba1b5267dca0f153228f4181840508ad33e621d8b2099ef0bac14f4cf58ce619d4037446588e211941aa4cf380d601b41f94cf18e9a1cc2677c43101e20d5a676c31d19d70ffc1a34b8f80722e3a674c5f70b8230e2673c44510b5339618b83151439338e22286b510b5338637d86fd1549229649e88a499bf126c2a74cdd86da0d2266dc85f10ae10b443e4cd9862e0cca66bc86517e9335621e835c99a7218442b4cd18c8e2d92667c29b0f49333640c89d09997152c3cf4cbf8f76278258fcb1f13ba205c65f4cc983fe2cb265fccbf163e27744e2805d00c2183433f4cc78606117265fcc53163e27744f080a9014a017403086470cfe1bdc4398cc6997b0ff46424c918e061f6c58e4c898f922f1a63fc31506ce0d2258fcb1f138930be1fe8848982b00740618c2e982326b407a89b4963f30544da8c1118a6029c0528b1f0be6037c41c883f06ce0c541a483fd10b6120c4f2840b13792e9620a8c8907fe279443289bc963f3234608866b139a2c7c2fa84c7174a13844e0876919792e962638c1113aa1d4c6298ba4982b30446298c1513aa1d4c63f84c7174b20e440d8ba513a2279437d8c3710ad31fe3238c53191a2c7c608866b182a17d440f85f301be03d44d6862318fe2fbc2f980f5135a152c24f84a1190303542f04c7f991a19ac4e6881f0152029c05280a3128e018440d8839107e130c1be852701aa1e1c08581b9137a0e1c2434c15991a304433589cd163e17d46298c150c2603d44e085f30ed216ac2638c90989f12bc27e4c15991a2c7c40f8c110cd6188c4d685f50c8e0df440d89d101aa31542f0881309420cdc60a8c8098232c7c629805d00c2191c4f0867f0dca182c30789ad189e275460889ad103e029c0528085128e25b403089b506e220dc3dd83c113a2319425e831501aa2fb419b89bd03e6121c3918775073d319600e84e701fe17ca62dc7eb10ad313e3238c11136a0dc405380a5062a03545fd833513720f041ec89bd09060ff42168b4913c9304605380a517f626e441b8bed078226f42138482963f3234629864718fe304462d89d50bda03d44d685eb098e03ec06f89e118ca251c4b68c4f0f562fec4ec89b9197e0a6c58f80210c8a13641da89c10c12035462a810d101e00fc5f68731136226f410a8be2997f31544078cbe998b1f243d04cbf986e1e8262dcc1118a617b407a89ad01f6037c2f58c7f13c2207c4a3896d0c8e138427389c10042182411f8c4f0f5627645fd89b9053607c440e80d5040e043401f89b0982331fc4f08c530c8e32fc60889d50bd6139c4da836718b5330e25785e098b71eac4ec80df136a251c4b6883707822fec18a89b906920ff41db8cbb053603bc0104c11936a32fc06f8c7f13c2319462986470bd6330c4f28cc518b61f2442f83fd1821331662980a9014a0174030836d0cfe26f443586f698b7131c4da872b0e66203c37d8215043e27444d88c5b014e028c6628393198f2fb44de4cc584fa1c7413a4cc3898e26d405380a50fa220dc399884915c20f0410f83fd081626e44d88cbb137a33061c9847c997f314c2f64c7f98fe27946298c8d0cd627342fc8c650bd6131c5d289d509c2270465ec5ab1923324427e4ba5974a317265dc08512da03fc652c0c3077131fe6298c8d0cd6273463285eb0bda037c65280f5136a31fc4de836d062a0d241fe8ad698ff219442d8bf518fd329606f84c70bf202144b6808900c226b465289b501fe0dc400e80c30c8a153c65b89bd10ca215c42d87c90fd60ff44ea8349197320443954cb78372325a65ac3fd08b9329606f85f9191626f4651c1b90706325e06a810a98cb1da463289c0991b314c05480a500ba018464686790cfa1bdc64b8871107a) (ReplayFast.packedGroup 6 0x1d946ed8e3f866e244e40785d10e311e5e4258405082e10646f08847062e17043248e2f1b8e205431585d90bb61b54002807b0f2e155406b89129c6738cc5458ab30d0a212c6c983fd080a38bc5188a5b13fe0e2c6fe4e3d90322a82719ce330d0a38d271dc7d115c138e60fa81fb183d38de2638cac9c6738cc71ac817151138ce425840507fa0e8c40b8da314b238bc718cdff13f938be32485c11c4538b62e185c5110138ae32c8e049c5316ac30286d28ae70c5c50c8a0d102e285c2b98e27903628422b9c6850bf217042b94e2581ea0492711c5fb17e5388606a89e69c3f17244434e1d880a212a70dc57d15f5386638c8acf1c2f157c57c4e1589161352709cd93140538464e9899715f5383e07a85ec9c1b1c24705c5c7102938260dd86da9c0f087410c8ad09c0b16943694e039be2285a700c30308ad37fe1c48dfd81ea0d5a6fdc3cb1bf307ec1994df784be09740ec822c9beb16ac5344ddd9bba206c53e4df38bb603546e34df186060dcc22b4def882a0d226f6c7710e7937ae17c880c9bd3106420b8afa9bcf1bf440a4de582662ba26f1c5ab0a053786050809d0db1377e37d86fd14821fac52149c99392006400a8017125137766e68a75157a29ec50589c3130e29c4539837b03fe17046e54ddb9316271c5068a8903fe0dec6e544d1896600344814495892a15d42ed85d9019e13d42ac84d09bb30c5c40a44d1896623fc48288810e0e13426ebc8b51151375640b8a189ba7205c54b4dd18376373e44688c6922706ec29b8913118d373640b8a7c9b970c5c40a833719b21bfc38080d7019e0f2c44088991b93196425885d89b8f170432486d30daa2e2c44f88c70376054c316457392e626bc4258419082e192440a85db0c5a18ac37f87010da602bc2b98ad09b8b1b545c6865915f5370e1bb837b140d37064258405149936fe1bd8367140526561e189949b7b29fc5398dbb8d0a29c26dcc28d0f4536de35986b5003136d62c485930a5536ce54a899f13b627f436a86d3036a06bc6d8c5a90b462bea6d7ca4314ae0ffc1d54dad92621ec449f4dab9b56280c1c289e89b570dc41b789e69b5306840a74da785d60bbc0f84da5847a1d1a6d1ca2f148a364c55a4da185361e826cfc58f0f3d365e01d80370bdd309e3818c269a0334046cb4d9d880a105450f4d019096364c6804d9b9b2630d45164d99834205326cbca35177e28726cac0910d79364e20a884a8d7710541d446b78d76024c35b4d91811e022c35f4d8f834a04026c6c1a50205362e3b0876b153d0136051804c9b131eac3dd8a9c9b0f2a3c30389f696c32d845394d8181f60d5a698c30f05721e825b0c60713e126a6494864d12d92696035814c934300ec01c8746933b28bc4b581ef06a926260f68988933307fc5974995862e0dcc62f499187fe0da422b498d8a96127a4c4c2bb041925f618e83ff06d22c2a010c955004125e64a8897c92eb25344bc497192c625d24b6c95912e125ae4b0896c92af25944b5493f92be24fa49ec953127924ee4a4893a926f257449b493192b624c2497c94b125d24b64a7892c9253255c4944985884e2d8204bc947012d24564a3891491fb251447e4035804600d2015c941005526060138d3092870b7c6c0404d80460132024c0230091012e011804a8087026c021404181360102022c09b0089010e0168042808300b40204045805a011204bc943012d006600c8096802f005c04b4015802a025a010c989004125f64c0802092f325e40104975934a00824b8c991004125b64d0802092d726a4010493f933a008249ec985004124ee4b88020926f26640104931932a0082497c975004124b64be802092532634010491592da008247ec96b0041023604680208117022c010403b8076008201cc039004100d601a8020805700ac010408f811e008201bc0370041016e47e805a801b23f400640839252020a445c92911152436494890c913f24dc44f488d926e2232444c9371111244e49b8914921724dc4854897926e225a443c93b110d233649d88cc916b24ec45a489592762252386c93f0e1923ce49f893091b724fc48948d9927e236a465c93f1195234649e88f2916324f446c48ad927a2342455c93d11611c36496870c914724bc3864083915a020a44fc8ab0105016e451805a913b227402d488d913e016a006c88d0019222e445800c911322240064887910e003247cc7d111f12b4e0188ad298cb00646324cf18df633c260bc375182d34d61cc8d3499f300ec67c4d85871233ba5efc87117bd2c9e01d8b2681cf00bc07341bb813a06ea0dfc09d037d06f604e81bc860b027c18240e9805e03a2115c031045508a60188228845b00c411644cf8066133a26ac03309a9134e01984d289a300cc26845ad814216b2698c2bb1a6136060538d8098e718546394bb580762ed25eec02917b92f6e0148bda8b7b02a42de44f1807613c2275c03b09d513be01d84ee89db00ec27644c180521302026c035009916fe05485be8b6f02a42db45bb815216ea2dcc0a90b71036e01280da861f029c1874313814e0c4a0e7c0a5039d075605281d4809300d4024404b806a012a0e8c0a503a12c8601d8b2081ff00dc07f4101806e0402123c039048d090e01c8242820700dc08144bd805212f206ec02501b90c4605383108427009c10941d3814a))) (q (q (ReplayFast.packedGroup 6 0xcdc0fa8e991cfa106420b87d71cf5376e0f7829c84af286412b837b15660d8c518837314b6278475d8a7c84af286431282571566376c75fca5b1c7b265471e4ddb8c4a286412b8ab31bb63a460ff8e3c9bb733643128a1904ae2acc1cb89df13460c5c40c8aa11d2229f430a88311bb620542fb86fb14da1ddc5544ebb872e185475e88309d23189450c825715660f341cb89e113be268c18b85c30b8a29f430a88311d763af45188347109621246aa82170d123a4275ecd8501ea17b42f7835706b21aa439c842f002e091275dc3fd082a37f4518425793be268c12b8a5b080a3ade74c8c0484af04144ef89a3089e3ae466c89df0bf237ec22789a3020a3ae47538417083239947418689159e39144528899112239ec20a8a3107120ff418b83c11d6e205423f81e505ea095c2ec84ab00853ae66fd8e6503ea3a6473e8419082e21147414eb794fa203c2278dfb1cca04144ef89a3062e3a9c1fe8419082a105c1d28e8314621a241c480f51cf60d6c10a81e88ba317442b94eb581ae033c44c889d1102372e44a82190086096a2e8c5d11b953ac61e18d7e9b97286c6e5881715693abe52e83ff1465372e1bd89e3134e3a3c6ee45d1902e17446e58a171b7e206c7578eb110953ace07a8ba89d6328441be89e70bf21a0450580f50be617b4263861314121d8c25784fd0d8e17642f0880f065e2caa757c37d13ce0d7c1fe8e9d86ae03d45054dcb8ba20d7c40b836306f60dcc1bc8a591d3a28bc4fe8dcb10953ab674f823f0be61aa47304ba98c262ea26e5c9dd12c21a046e58a7b085e10c407a85f3164221241ac8e9f154e09143ed801703de2ab42a487a69d3f08fc2748e609d3b27f451783fd1b953a266fe8abc9cf312bc2ee4dcb9bfa29ea2e8c817062e189473c844f1b963a7c2e885f91cca37ec19b80d51d123a6c74e8ea70832105c74186891d593a0e2fc8e8303763712753c3170bf20cdc06a80cf1bf63994424884b0d161a247538ead914a2b3c46088991c8a3aae0dd8ea98b521b6a753c2cf05aa0b6412b83af04b204dc3b788bd112a010a744c765165a3a3c718c02d0062096a596c09b013e097a2e8c5d107fa105474f8b2c85070a0c1d64b2d945e29ec18b833701aa38c22e8ce9f062e17442fa8abd0bee17ec53589fd10962124340868b0d1217b407a8a2f1d122cb22e8ce9f0ba22122752c12d0c7d3a2653d89db133e033c06a89fd1bae184c7444ea3895e1d9c2ec880f1655174653d87c9062e0cdc73389db133e376c40785d10e321d243b3875114d62e4c5534ea18782210274fc44f062e18940ff81f503f6399c2fc8e651d363a7473e8e99108a106420b8dc51d0606ec06a8e7b17162eb43f086d30cb238e445088a3902a177424888a29cf717e473d4e9d9036264a74cc5f910961a2434588491cca07d418b8e9903f607d40ff83170cb2391471c88a1159e20543f187e705aa228c24883a90662177274dc81b139d3a6673f8e910b86176474bc49110293a464448887117e22a409b8e969ccf206c54f4dcb862e26bc4b98a17103617e45088e67066e372c40785d10eba1c62733c5f9103628444b989af062e189473381f91cfa3a44340868b0d12211474286471c8a18fc567812d1d2f0b541d74e8583f2399418b8e7f1d2a0cc47424e958bb6178471684b111313a464d789730bf2399c732844f062e212c20c84171b8a3a0c0dd80d5066a0f0474888409d27229456788991c8a12c42f04e9192e626bc3238db10da539f62fc8e65108e21243458689082e39ee45288a9159e226472284a71cfe221a73cc8171cf639e452c89bb12fe39f4747c5f9062e07fc3b28e3f1b953a362fc8dfb1cca25fc4dd83171092340c20b88a511522b3c46088991c8a129c73f888703ea0cdc06a89ed037603d436d85ed0b4a184c5254e7f8b8a033c2ed44a78b86129c2ec4e798786336431288171cf6101442483c31cfe1a24345831703fe206c4c989cf1cf13a2e18b8335019e267c4ed8dd78692355c6eb80e69d13383c5174e87935625bc742c3ab16e20ea273fc3171096106420b840514b226ec4bf85f91cca37ec6e28e831cfe06ea741c8c1118622947228e8197161b4a73fc0d5066e07fc73ec81b14a539ee18b8625135e25cc503840507862124425868b0d1239e6732833507560ea40678b7098e726d44d68c73138939de2d58a649ceb1f4452a4b31826e2cc41434e738f9a2a72738c7cd14ad39be37e8a789cdb0e5c1c589e89cd70a443d04e69878606c422c4e678402389a732c317079a398e06b83349cc3006400a80389cbf00fc12e45578aae1e6a72ec8bb11b20a1c1d68e5b815e04da72cc21504b1395e01f85049c3307fc37d87e71c3139563d48a9e9ca707fc66c4e4f8fa22aa25b8c2d516e1374e2c78cde841b0b0c10645738ae62a5c6e98e4f152939463e48b889c9f283c725ca811c962c52726c7050e0e2b42725c37b0b82272c4c7831703fe205472183370dfe1c0406b80cf11021ef444c4dd38ae6374a724c7cd15c138ce3e88a908ae715cc4d389e314362adc54685c1102e2ad41bd85f91bb6377640d8aa29bb707fc6e5479785ea20322b9cddd0ae638cc3cb86851bb5391e40d8a829c8b197432c8af89c870dec6fdc3171bf51e5e2b985f90f2e376e6ed8a831c83206c5454ddb86f617e440f831703fe) (ReplayFast.packedGroup 6 0x1f1618b85f91e361f14733ce17005e00c41a789769c2f0dec75b8e8c8f8b0dec344868b082a105c2028977114a1f147754059862e016470b884b0832105c6d989af12e6285c1be85f901aa399419a86d3079636c26d9c3791096105c20c8e671bf617ec0828db29d0b07d419b4e678bf6237c74081529c2f189418b868b0d12399c50c89af12e6285c1be85f901aa17847328335066e0f2c70b88491d0a389a70bc6891c2e3c5a605c317079a302a733c6250bf6237c733884900f22acc141c7d90d0218942fd88df00f225844ee899f0d161a2456782830f920c5c3e68aad1d4e0f3475cce0907513a9e556899f0bf6237c56788bb0c4a0c5c6d886db1d823a6670483ae8e1b0024386407981aa0de4344868b062e054c03c8e99066d399e20b86890d16054c55983791cca1a043458689082e054c4b089dd133e3c5c7338283862e0a941e58aff1c4618fc761812d0505399e57c87bd1ccd054e06a85fb06f20c5c721833703ea3b3c017802d0219016602c89af12e6285c2fc8ea71096211c20c8417080a1f2461a87d702a62852753c9e712e626bc340868b0d12282c07a85ed0be6184c2638a091d0e21242fc85ab0ed21f6445288911d1301042814e8794160ff42028dff140d016602c884b080a0ff47448de1108e1f244258405082e10646e7899f186a1f5c5568153914a230418b86d503760f340a983ad1c130a043d04dcf9096101420c8e431e36373a17bc1bb118616a457c4255907218fa02cc68105ee016442488df04a9016634082f700b2237e050809d0db50bde2fa85f91e3e2af212ac7c90d020c5c12a83cd1e360ea41d58ab313fa29ec140812d01ea18fc32285f30cde12742c687a10a9d0956344868b0c4a0c5c12a89fd12de39fc74683c31d0d0956344868b062e38241e1837308ae11641d483ab05ee0bf436786251cfe04dc45f88df113e33640198003005a00c44c38255050e140c6138ef89c1318947048a7b130e3a32704c6890d161a0431280f50bda17cc30984c71bc6267c53587d90b5622947044de39d1a00b44c1876f1bc53a361bd8eb91d4d016674680589d1317e452c8e8913f93a3678d89fd1d1a29ea78dc37b1cc93a361fe8dfd06be0e2474640599e36016478e8a7b1576261c1bd8eea9e3b1a0479086811c86267c4fe80f50bda184c20284170d121a2c45288c103761b6c78e837b0b5629aa78ec0591dd53c6e20284170d121a2c78e8a7b1576261c78d4f1d8d023c74790c5f50bf23c7e2f680f513f93c7620284170d121a2c78e835f1d1a0e244b78f1a9c1323047044e8d908a1014344868b0d023a3452c4f1d87fa3c746fe896e9e3b101420b86890d163c6e45288c11e3306ec6d886da87a30f4415583a89bd71f646f54f178832105c5674dcf8daa1b4c0dd855b1b9d37be18e8dee9e2b037c2f64f0d959e1f0457c4eab9d02229477d87c591823aaa12bc7c504ae3c347884f13875618a44254f1195023c3e3298bfa9e1b3b6412b4f0b93ee28a453a8a651d662a6a784c537122e016c4b3800c9e0f20644c94f0590322a0a0c4c189016a04da781c18f030a043a780c6fb0ea21c62778c18b1de13bfe00b892e9dfb005c4b54e058cbe381277dcaf9159e1a247408b8b0cbe374436c47958f2a0a1a77cc9831d66265a77bc0f5024d3bae202841708323baa77accd91bf63bce0fa8ae89dd737ec57c8acf0d123baa778c3171bf60cd444680af1ddf22fc09b4eed9bf62be2775c8c3159e2e2c0dd86d88f8b095c3e28ee99db22a623e2c2570f8a3b643c84ee3914223841434edf914a2fec33186651bf622623c8c317079e0ea4424879105021f243d08a928f331e641434ebb8c2a383a72dc3171cca396c19a47c584ae0ff420c8415082e101476f8ed9139a283c5138a511dc60de44fa8ebb0f893b9e10a8ba08f8b289c40c8a8f17f6191c331866513ea29441c589cd12b2272c4c787b10f8a2a4c44c88a50ae20d5c1aa8d8501da1afc31d854b006e08ec00b4ee590322a3a771ca0f103226645474ee1914a1f0c44c4ebd9032294a736c81913ed31ce7368c731dc2206453a8ebd14513b8640c88310c2a29d276fcedf1db2283a76fc4170832189476c898f13962a5476ec37b062e0f3c5fd8e4319b2399419a856103ea033c2e78899113a221c40a88b911621c2409b8edb850e0eb276cc65b17f53a261c48e889d031a247404ecd914a3b345674ed7898e13f2066c5f9114a2b3c7228ec30bb6176425884a9113203344414ed5895e1402769c4af1d861762768c543169e2102767c5f9114a2b3c7228ecf1d86176a767c0d301963b3644c84a711053b2e2708746910b3b2440a871906462212764c7010dfe220a2e8c647108115ce2e280e884af15cc12b8a971532283c2e88a5107860dcc7298b148ba3205c40d8a8f03fe272c4c78317152a0dec72983c1066e033c06a89f50ba2212c42486810b0629cc7648a271bae06441a44ec99b0a0e244e6895901ea17cc1ab8359098e10bc10a8ead19e22a4273ec7cd1525174654a876507fa1054513838908fe0bd412c821506b603d453942578ae6174450c8ab704ae39f44ff4ec7880a3ac2762ce451c463b0e2e185c5110539f673e8b5f15653b060c681b50d9204dc2e28e229d230bd42424b5f9d2203541bc8b5e9cfb03541bc89df13460c5c3128e651bf6)) (q (ReplayFast.packedGroup 6 0x1dac3e887d715523c5c454889511aa3bb44ff8043039a18641c48df705ea11f41e08e53066a2a840638773024a1cfc39e80ed047e136c4b84eed93be3bb43de8aa105aa29f27a0c60516293cfe3ec88489dbb1f0c76e87c111313b7633083d3106d38162d586051c52381436c86611db93cf63de8af886ff0dfc0dc845c9d0f17e418e83491bae171405680b51d0e176a79dc4c717753ce63098e0e9e6f07dc7674f358e0e08643964f338936159425f4ee98f7e2be2747c0591dd23a3a798c7bb15453a3e02c8ab7102e3a3a797c7bd0f7e3cae44a889c9d1f016450d89e3134e2a6455a837b1e563a3c5514f2d8da6061c36d4f2b80b23ca640d8ab69e4f17042ec4f25836e058c36a4dcf8f522ac2437c0ad01cd1e56166825c8f23373c0de425783ce1e5202cc79100b2095c4378a971e471eec7724b5f914223841e7831716bd3afe33186651d7d381e3828e0699f71eec547486f941e0e8c4378a5107860dcc67d4f218f7628423c8ced90f213bc61bc8bea96bf2cbc7788b5e9d7f1f0c6f44e9985021f243ec828711c222843d089d69d1702846d84b5f875a07d414349638f762a6a3c8c0591baa016412b88171d7e113c4ef89a30f221a04345868914fa2d7c4ff8e990c2a28c42f5836315c21f643e88dfb1cca2b3c5548db11c8a378c27086db0bee29b23c8c9df1346212c6c9884707fa28c43c887c90fa22aa44b18a6d1d1627fc6fe8a7c92c727844b187770e7a1cfc26d84df047e09044b88e6101ee0d5a78ec907099d3c6e5bf8a1e9e333b0c40a4e8b86f2211c3eb8f171d163182788c61115bd3bb61bc8c0b1dd93bae2028df1878637c276ec1af15f53b062c385ba9d331a0475d8a7c9d0716342a74df39be618ea3c8c38b10de28c202cc0590f223b6454a4e5b857a1e823c8c0591cb6263c4e58a0f1e2218943c88419082e3b7272dced900b1392e2d486d29c2f22c4143493392661f1a70ac7a915590bde36a86d303060bda704c03f17b2043c06480e89be706843214de38376373e44f88c69b8f09043a34db384760d526a6c73d15352dc62c084fc962b00fc3e2c5031c2a1412141c21f16fd01e618b87c480b30c5c02c8a97141e2a541bd80791b26212c1fe840514a22c54513828313e901e6507837b062e01e458ac0d5066e07fc58a4079941e01e472542d58ee62e4a03cc9f50d02283c1bd89cb131e0c5c16a8f1b1c8601e440d8a8f03fe0cdc06785cf102a1c0437f856115d11b1618b833507560ea4067818d16e10b562fa8abb0bfa298c7078a2715c21f4456f8a9080f3189450789cb131e0c5c03c8a5105aa21245bb87c90f9a1f645498153031a3a6216ac9f507fa10545138283871237f45394153913e249c34840799cfe390c78d8317080a0f0c602884916ee0ea41d581f505aa0634766405980b201e44258419082e10140a989af12e6283450b85c10c9217e46f94153850638bc6d98a890cba19640a9428390960a0c324865d0cb2262c4e38a8906f617e477542839096101420b8419108e364c1418a89133e276c51789fd0fa22a9c6e385f7157a3acc53542838bf237846e740798d0a1a2c344898b138e283454485f900f2390c78d8e17082e101478b889f1c8a231c78c405984ae189402c86c51096211c20c8417050626bc4b98a170fae2b3c45d8e451bc60df46a64de39b26280c4258405140e0ff44f383891d3935361e5831719b2396c15383ac85070a0c1bc884b082e1064423865d0cb2054c4cf89db0fae3b02451c7c91c11054e06a85fb06f2212c20b8419108e0c5c72183371bc207fc0fa8153114201ec5d687e11c72228a3e2c3cd1a990a0e4258d930cba0a0c51789fd1bc629ea141c84b080a105c20c83fd1b2617e47218de11d060a0c4bb46c58c8e0c5c340868b0d121b144d78973142e18fc09687c513ce0df406a83350796391478b8f1c8f8b25cc4d786890d161f1478ec8491d0f0ebc1d582a905aa391456747c5882a3a1c50146c58d8a1f1277ccf171d4f158457c46c586f21b1436480d51d4e026c0884ea786f21a24345862500f2267c75388490fb23b067458ace9d4f01e44cf83790d123c5c745cdfb1c89399e56788d9050d1f1636286c70d02189418b87c51cce026c4ed89b31356270c1bd841506922dfc06f821f13a62ea475385f29ccf1a243458e67133e28bc20a836315c23a2c1e58e451d6f1f645674e678d120c5c7218e451cce3a3620a89771e2d1f1636286c70d02191c74687c5013626ac4e180f50bda17cc3098ea7898e26fc3b785029d1b0c5c4fe8a7b01ea18fc2f6812d1a66184c0268de31d1a312452c4e8d81ea0e24090846d1bf9378e1fe84051bfa0e2452c47c58cb2197436286890d161a0431283171c86391444c88b90f8a385c019800112de261c09b80f5075617b41e186131bc51f161fe84051e2e0a0e4bf896f1bfe261a02cc3a300b20a0c6c98da3140626cc2fc8db31b9d0a0e18b868b0d120a0c4d78973142e280c2fc8dbf082a2b8473f8dd716fe355c06a8e23159e0cdc0ec8ec285070a0c3e24be1850e0eba141c6250bf6237c03c8ab3145e10541418ae080f31a243458153082e01e23e2c7c5014202744ed85f90db51f16344868b0d0218943e2899f145e29ec20a836315c23a2c1e183cd07961f443ec8aa7114a36c446081bb0db617d42fb8be10bd5) (ReplayFast.packedGroup 6 0x1f34713870d87860c5c60283a9075607e4100818d1ccd15ce16c8a1712e6252c4d889af14320c5c74788710e1a28242b986810bfa3bb440d8a11095e1ea450a8885141a1a3434785c1159e20542ee80cf1d9115ce50b8a09009a113c4b989af0d86384c19e8a0b1c0e279c304837d1816212c4238eed08321f5c45288a91036230445a8a11037e12bc06a810b0ae61772386c2d914323a3c38686811416182c40d8a1117c217aa701c9190b592f8626384e1195a284a386ce8f1416384c423860b129626c43e487d1142613843a38241047e17ac2e8c6a30d3e398216cce8f0e1a0b647a88be11c110b66386804d05b20c5c747844f0ba22acc5368f4d06f61a047ad89ff039a29f43078e070de61bdc518856b082a0d242dc80df0b0e17c22e8c04d1d1e380c2e88a7b1e8a206c54f8e1513ba2584340888515121a3c34689db133e3b445678f171e7d3b466fd8e651e7922163358ed08ba301341bd876b1036096c5968eed1e3617444248ae10832390c1bd86c30bfa39947b18b8b0afe3d5c27e803f095e27dc53a8e07145117461bd876b04b62cb47768e430d86160c2e8868f1ed5096e0168031132607fc12d45d186f62cb472185fd1cca22142e88a82910b17f41bd83a30cd6221434086c314ea264c7b48f630c1e061c4fb80d517b13c6e18b898314ca07fc3de833712263c6c40a4f6f8142027c4064f6d814a02a458f86f49ed717f47328f629ddb105c79f4b2d965a07fc4e745d183fe394c75183c10ba1380e7478e0314f6206c54f81ff1dd93d161bc836313fa381c5174eed809a0c5c74783a31b46381c7b54e8d830606fa701c84b108e1f243e887d7009a206c3c68e4306f61dac7328eed03fe380c3de8b2d15f237a4746896f1c0e261a776ca651326273c6a685fd1bd2131c2d384ab09f9314e77680a50152314c37c4f1b8dfe1c047aa4e07839a183c62b470d9d1e1c347a88e071c13382452d4e079ea23c6c7a88e071c122962703cf511c1226ec4bf8e431096211c3eb881b1e8a294a386c2d91d1e1c343408e07156629ec305881b153e17ac26384e1195a2a9a7b5c9fd1df30de46314ed19da218ea703c6811d1e3be41bd8e43062e1dac2798e8f1cca206c70381ff0f7a2cb419b8af901aa244c449881500861bfc380825b00623d52703c3170ed61a041d18a750c163da4541868d0d1e170440a89cf132617ac2f684c709c2037c54d8f5d1c0d3da65ef866b1ece18fc0e2814d01862e12703c7d11c0e1cca7aec5c1062e033c09980bc9ddb029405486f69d231f3442448859d42394a386c4f305b23a3c38689a313be2acc1bd876b1096364c42383fd0832105c51887c90fa21f5c4548acf1552225446a8eed13fe010c0e683891d2237da386ce8f07461c3444289fd039a3d727b3c66b0d2e1bca7aec84b108e30d46d183fd0f922ab41c484850f420b7c6984f55862e37ec73283371c632bc444c488589e60c5c1bd876b1096364c42387d10fae206c78581ff165a0cdc48980cf1c62221478b470d9d1e1c341bc8317103603546208a9e9e87085440382588e1b0de422783170d86302c4258d93108e30d420c84170fa21f5c701881b1326273c78b88a9114a035430088b511820cdc0df81f502163b0c074870d1029380e1bc83171e950b667478f4305b221dc5f0cf5117c23d547018681062e1b0c6fd8f5d1ea62ddc42489bb12fe292c4f687d9149a183c2fe8e651ec606441a48f659c1e287a7b1c89f159e249c34885c115f23d862558f5f8ca217627aec681080a36744f68a4d1eb3183c7074f559ea23d54701ca59080a380a7aac6c31bf6302c7aa8b7710923d4c3ec89bb12fe292c3048f589eab1dac20289bb12fe292c01f86091eae3d525f0cf510d860e8c7048a5912a226f45f089ed1096211c68083fd0f921f4452a8f5d149a183c07a835d048217b43518e9e9ebb1cf440d878c9c1310147a94be19c3a26ec4bf8a4b1096364c4238419082e1f5c44f88b7118e382216cc04d062e113c43889a313be2acc536837b1bf63d347ad89ff039a29f43078c57146210541a48b7f15c2085c5bb819105b21f340418dd711c202d45f04f5b86f637ec3b589df13461b0c01f860918163d5c7aa88490fb23d6606a8bd9030e227c46381be9eaf2e2c2bf85029eab37a42d3855f1cad3d365368ab313be268c227804d0d86212c6c988470832105c51887d7113e22dc4638e0913fe07341c48a7d0c1e3132704c37b0c12302c0df8e089e873a3c7a18f4d10ee3c6c7a8c37b06e6296278dcf511eaa1a0442487c90fa23d4c4f68a55149a186427087470be2085407a8f1a9eab1a042028d9d13da18647078a4c9ea70f0c7004f5186f20c5c40d8ef101aa0f0c19b81ff14a53d3e4ca8a829e9b1a044388ab31df30dec77c88490f921f445548f4d13fe186453e84e10e8e17c410a80f516fe28c27a6c37b062e29f416a8aa11e9703546204f4981aa177277cc681082a28c477c89ff0c32383c53e4ef9908a390c3b5837b13be268c18b8c0b1e922aa479a8f4b1e2e3be47618c549e972e2c2bf880d0e6609346314f498d0229f47a3c60b15bd3d0e7a1884a9c0729641e18e029e8710144238f4314b629646e189bb12fe1f5c40d8a531c863d1672983cd0f7a37a27a1c8470f92105c20a841907fa13cc18b88711346277c5598a3106f6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0480b87eb126e348481189a9102a356c41b870507be1f0444e88870bf239fa811c0130022003c32d8bfb125a407e0a4901f0c892c0601480230026004400787490ea61da44ae8b01127940860a48641203f1e741df501d808a043280dcea10665406676c894ea01710dc434901510b53e3606a8f8c9f7b3eec80a843710b63ef4805895aa02f1eac4af50158d6a25527dec0130022003c4328fbca01710dc03180130022019c007881b12e217047fa892900423e244ac867f1db218fc0a4892c9f77253403180130022019c007900b012a10d43f987f70a9e3eec80a881b0b823fd449480210c763e2433f50158026003c008893712be0c5459b4fbba0161fcc7dd4ff58026004400785c11fe9402e04b87f12016403e807895e9fc300a401180130022003c3a487551fc1404e216901187d20eda807c0130022003c3d5900d903625c2805c0970fe23eee7dd895e9cd3100c734500981ea2552803c4191aa540160098011001e191c3358929200717042ed4bab8fae2eaa800c45d02ba115a7ffc86310ad3ff617d8d5710193fee30985ec9ff3203422a86da9fef170462a4ff580421aac4944ff386160bca78bc1cd0de61bd430c8f169fe31fdc04b4fef846a10bc1ad4fed84020f541994feb856a2bea7f4c41b1aae21227f3c2990f4104260d580df004a008c2fa8109024625227f2c40b068d3f8e2f980209fc3149c49e47b192b61ec44af4fdf9c5a3f7640a8fdb8e2a17727ecc5d7066d1c4640a87110bb13f5e19b87170bc13f560e684849fa713844ae4fd19f8200827e7c1ab02413f360d584589f97018c01280230256049c07981d29f7f07fc4a289410f7a3efc5954fc98dfe1c044404fc780ca008c013827b04fe0b841884fc58b8a170c5734fc3860609627e0c02500463bda7dfc6ff0e022ba27dec7bb12e1264618189909f771ea44ad4ec18a523b042964fb98eee13aa7dbc2db15f53ed62588fb389522ba27d8c7bb12b53ebe0ce863e9f5b009401181c101e204827d5c19f088d3ea60cd81d29f4f114c0854fa58c92388a7d1c1ff14353e861dc82bd077d3e7e181876b10193e761a48f81081222927cdc81106653e6621e83b69f2f273400b801512d93e5631f864502f6159c0374ae783f22b9a7c9c701063220527c8c03315f23e127c7c81506920d1c38280e101c62b4a7c6c3cf06693e2e35987f510bd3e264358b729f0f067407f4f858afe3e0e0c98ace9f030d2416b834a9eff08e41c7827a9efb032418d83349ef71e04023852895eb1c0c57a4f79802e006401b4f77839a04aa7bac68d17593dce1bd8e529ee3182453d4f698bfe2f627b2c0a1013614144df4f5b8d1a211a7a6c5c10c593c7e34b8f689d7f22cc46180e9037e042a442ce8f110a2d7c75f8f1e9e433b6c1d44f05879e0c5c5fd87c31e0a212a78fc84b12e626bc1e7831717f61f0c782c6630cca2be41d58eed16ee06345674edb83b60a9c1434ebf9d7e20647904ebf942e3afc76d8f1f06fa3c1278fc3cf062e0cd406a8f059416183c4f34edb8d0210545018edb06fa279c7078a0a9dbf1d745084edb8d861a0420a8a03080a10644d78bfb0f86198c3328af91416230c70785ed037e279c06f8601192d3afe4b989af1d7d31ce0ef820296bf22147478b5f1e3e3c14639861b0c1a3b6c1bc89f09db70c5c1e78f5b1dbd31ce3dd8edb06e60d8c1bc86811e9a39b46398f6514993b6e3dd8edb1dbf2fec33287c30cc6228447083cf0f560c5c76f83a91dda000c1434f638fa23dba782cf050c36183418b83cf1ec53dae06a810c9ec73bc44f84f059ec63c7a639ce6d10e631cc7824f638f7610541fe868107462fec32386531ec6101475e4f6390e61bcc0e281cb103228a45418a75071618fc6c0814c9eb73bc44d54f1f9e3e212a7a2c7bb1db53c7e3dd8edb1e0e3afa76dc819139d3a6624082e11cbb0b041874b5f910a3a3c72e8e9916be0f3c18b8f449d333a645af8363145e0de476d89fc9d333a6478f4f4d879e0c5c5fd862907553c7e5af89db133e3b7e1e7831707563bb45bb818d1dbd3c6e3d58aac9db71a047078a7a9d332d7c20a8a2f0d020f3c18b8a7b1de23c7a5afc3cf062e0dec3b58bfb0f860ccc77680790f821eac0fa8b5f07523a644244b5f80f20c5c1e788451ede22645af88b10c523b6a72ec8851096397478d4f459de229ec30789fc9cbb0dec72e884a9e37267c4ed8ebe9cbb105c20a8419108e30d43e88f1b1e1e397279ec64717f53c6e3eb87d11bf6105c20a876b17f601e43e08807113a37a446a802d1bed3afe42387d71d7e2fea72ecb2f03ea37ec78d822d11a60c5c1e7833517f601e472e4f1b8136027c4ed8e258ed609726eac3891c49221616c88851ba93bae17d84569c4f0dd45f5488585b23a3c4428eeb1c4d3c5e2c285b89df31c1440a4eeb8d020c5c40b8eeb10322a840ff8a7d0bd63c5c77c89fe9e2f21cc0e683970de61bdc418856b0a1e161c2dc44bf8a12126425f4eeb8c1a29f2768c7a914f1399e06a8e789cb71ea4516488585b22214713c8171c273bac52d4e09893a16342754be1901e1caa442c2d91d1e205c43983a31096364c4238c3507fa28c43e487d1155e0e2c5548355048234c4242847f0396396c1fc4573908e30d43e88aa485b30b6450c89af12e6285c2b98a07080a212c776884916ee) (ReplayFast.packedGroup 6 0x252a604c36107fe3022661c2eb012e1fc414f4c43877224b239cc94d062a0b644a88361002600440078739199225c239cc2d912a225340098011001e310c4ac873907fa102c4b2886316e6008239cc81b12b6253418a80d505b225441b080130022003c661896b1886256439c833703fe252c0fc860120620f5c1ea8105073a25144a08023004e0d241a380df01c20854010827b04ea1d2417a845d020e40d449485c10ca23ecc2ee50358d2e2e142f9860b098e3b544a9503390962ddc0a95031862a2faa39cc0130022003c661896b0e723fdc494473998862564007801100260b644a8894d06c20c5466489710cd6035408280210d2e18fc7c38739127a182c5c2502f88162d2239ccaf10e7140b62c580969887004c008800f198625ac4a682d9020a0e7418a895106c2008c01386070372310c1a3845d042a0bd413a892f049e320e06a811098870b644a8894d080e25144a08409002600440078cc312d6320c621860703721b6c2bb889f124e102c71185c10d29320e00780110026253416c895107fe24b420589650812101c1fe831506c225144a080670c8e2fac32486590cba00841e083d512522be435583b7159e18ec42f8571190540ae18a8361199140a616c8951129a018c0098011001e0ff41ff840b125a2594430885910b61aac35986b5204f36a45c18096a033042c0d586f299930f645f54cc385b2254400780110026205c4b883d9129a0c541b08bea95e317fc66142d98026004400782d912c23c4c3dd895b05b220644b049a981aa33222dfc2430e8d0b6616c894d0052004c008800f004e16fc4978af112b626a43a48722935325344d489650026004400785bf125e0d9c18a9019126e087c1a587d101be004c008800f108e1ccc34084c71fc54066013894d1352259416c80130022003c2df892f15e2256c014901912e21c8c18a83671f7a25144a0877312a61f0c2fe90271092211c1fe841b2052198c3328f9115f220d456783351716175c27e50298f8625144a080130022003c3d588370f8224fc1e083e107720edc57c8299159e15c43468097029224a2813c9a912ca0b64009801100ce003c3e487cd127e1e7c3d0829904861d1c2c6854d012e13ac21586ad02920ee431f83c1204b191c41b501980260044007892f0e722bc61d187bb15e223ac0ff8367062a113c19b833302c20adc1f15017912203540214af183fe1d941b38315066e0ccc0b0844f128a250415b83e311e222842af87190e021bfc5784fbd883a0d240c8884a9b1b02bc09a45bf8b7e3ef480b894d0b7e3ef480c83670c8e0c540098011001e194c4948d8d204a24ea6c6c2d9004a008c0078393039a183c09081031b1a052431f501980260044007901912760c541b39025906a2faa811c41d01c60d2280cc3931eed405e32d89589f7b16fc4d48965129a0c544a289410052004c008800f004e1eec4ad8fbd12a61da441b83e107be1f043918899113a1dd449b87d10bfa348473f8e2d1df2221a7dec7bb12b600a401387810e4516fe125894d05b226a44b280130022003c4b885bf1f7a24ea7fac0d50c02018c03390050cf13ef60078011002625c41f483a3089e3ef47fa8958a0171a14425862d07fa04b41dc4ff58c0e0d9c18a894501aa2fac19b82b31e323fd432e86591ae13fd66aa82b31d023fd444888eb201606d41f1500b8db604442d580449feb25144a08e2d114a07640ed841b1a7e355c16e4fbd801e0044009897110e2180406a900510813c6606a8601128a31542ee81650aba35c61f1888d11dd2ece2e08fdc96031d7439cc81b12b516fe008800f07262c0416c83e9129a0d9c18a881f00ca018c0128023004e3c640908127035607042fa85bf08d20c2c1dc83b7053e025c40d814f0a921ce413d8d710f0a184c4aa4739802235c412445bf8022003c4ac82d907d2253403280630046019c013827504fe08541a383fd07720edc0a782e7053e025c12485490ef61fb439c89530b7e2ecc2cc4f1987262c044ac82d907d225341b3831500ca018c014802300260044007802701be0d241a583fd042a0ee41db8275033a0b7c081814f053e025c35485490c76191c2fc8f190356046436d859b0b5624f426e85249e330fa441c848096030b641f480250046003c43881cd1eee1204090860f0856040a16cc94d13522594012802300260044007894f063a10545808fbd12d63c641b389491fea25640e682d912960e4c642812085b3092c16c89649feb10544a28941200e21245bb8e869e33004c008800f12d625c44b2881b12b603541b88415063a25144a083371b2621245bb8349068e07640c88d5701c22b3c7648f189f7b003c008801316023c4e40b89709603253c4d4894d160225947de83cf082a0c744a2894117f621246c98b771e2601e43624f77804a008c7bb4fbd804a008c1af836506ce25244b08fbb8c363dda580c94f1db225624d4cfbb135210d421b80970d6625524d4cfbd1f762c0442c886b13521aac4aa49a992b2003c008801312e2018c6d489a920322ff41dc4fbd929a2c047dd8865103621644ad8435086e0c547fa80971b3e379c4af4fbb96020044007801310be215c216886b10ca253c4ac8ed912e12c064a680130022003c7dd8fbd201625ac21b80930f9225144a08067062a00847c486b512b2216c43289710b76)) (q (ReplayFast.packedGroup 6 0xd740098011001e20644b5881b12e2255407e80f5127603543008df912521aac42d906310d625441ec9025128f3c1442f894700ca018c00980670c7e18ec55c85911fc2153a831cf0510be004c008800f103625c4031806712b219fc76c892d0f563f8449f506185c60c42782c02700521c8c1fe80130022003c40d8971021225144a08ffd12f210cc21389651e0a253a7fec0130022003c40c896b103625c41bb83d908ae116418183010356252c3c089530042418449d8cc91efa06cc18c88130022003c00980d5103225ac2fe881b12e225144a08c551ffa1772830c109004a008c07a838d02413ff63318ffca0bf24ec494905d81aa37e282dc38920b303d45ce505781ea183c5c25055887a217a829c00f0022004c40d897107820f3c1db892ca0a3110c2228096a09f0bb4122504d85de0912825c389039a11f2824c10906aa0d74823c0f5074141160e286f0a08310cc4b2502985ae40a281fc1e303b20cca814c2cb08ad408619085c510293ff62518ae89fc31fc43f99021012d3f2e32988369da72e144944df98b82194c2ed410982122552642c40b062a0d845e2494d86061d162d5880c8e730f546fc45b7887e0eda27fc3d506660ab6156845685b308dc3a240bd819e02f2128c3d7036e1162084c2d912a22534084894f07fe0f0c60481ab1da504264a680130022003c39c89491f9618542fa82d912a232144ac82510c26254c27f819f034206540a489290c9217042ec84af12b6042420589650b4b216c40d887c82131ce44a48fcb0c2a0b64642825101e617d44a6895106c2256473f8025004604841cd824b062a398c309895302fe0d24084834689ff09447e585b7088216944b2410982120f5427f45b784a2024416c8951129a019400883bf07720a7c1e08fe1081616dc4b24fe185b21ce4642825112a225341b0831512b20cd4067833302fe2514814834908ae06ac07382ad0212391445945b785b21ce44a48c8504a203cc4a8894d06c20c540098011001e3f2c30a896b12b20cd406783331cc6024c03386130b6e254c0bf86b510be06a43e487eb035624dc2768fe10b5640a422f8d211f3e3ff48224fcb85b21ce44a48c8504a203cc031802500463f2a814c2d912a225341b080130022003c22c8c0918870f046214fcb82463ea42f6425185b225444a6825112ca102c642806303a61ce44a4831506c20094011834901be048c2d2c2d912a225342058c8512b21ce41b08d5510922ddc2d282d912a225341b083151aae102c64289590e7225144a08dd7159e033c72283d50669169618a8945128217d473f8d5510922ddc6eb425185b23214128800f00260044355892912b2254432485a512c2205c7e545a585b232144ac800f0026004412886ab12521a0403181d30e72252432485f90da6166c2d28c6f12a53f2e5f6897099870c54580c3611845242e14c83be8b4b00a401280230c26048c2f4852484a340fc16c8c8500c6074c58083c1198640e416c895107ae0f5439c8949190a25644a6831506c225140128023103e17e44858349068e037c12881230242184c1cd8953049617cc263881b12b612bc27e85010b4a3cac020490b903e32144ac87391292253418a82d912a20d844a28025004617e41a4834708ba037c0d881230242184c1cd8953049613fc00385c5019e39fc2ee83370cb212bc44e8897919a080a27fc9451282039c45988b71c8a2be444b890b0b4a38ac25584a70082220c27f82250afe1352580c94d207e0b64642806303a6256439c8949062a25441b08941002600440078ed307fa101c204902910be25ac3e48ff1126e2c0419983351a4241047e5839b0496398c0679045101a0ad474550458bf225144a08455060236c473d887f0db2410e2bf872aa08325144a085f50c26254c2d58e631ff220342eb830109fa132c73d4ed3990a256439c894d062a0b644a88361128a0d24199833508b2115c08482ad015a06c472288b301cd0426642895905b225444a6836108b206c422b873912920c544a080250046037c084812302421854309839b12a6092c73f80e711660ccc1a388cb055a07647698202a07f0b64642895912a2004c008800f12e240d632d8beca04f0c541b08348990b019403182d9204e0fec81f8965001e004c00880210d421ce44a49035198632127f8c7f51fe1330e16c8951129a01940098011001e0ff41ff892d076e330c42f50358c1e009401181c301e6048a642c94d062a0b644a88361001e0044009902712e21ce44a48021190a0f643078025004640d281fc2d912a2003c0088013204e25c41ec873912920084307894d062a0d84012802308160d2406f9034a04f409c4b2903f0d020b644a88bbf129940fe16c8951129a409c4b2840b062a0d8464287391292003c00980110042183c2f6503d91aa08aa81dc5950bd540e640b8960a05b0bc422550278e72252400780130022008430786a110c6215c42d902705e240e481d811701e640b437b503b8c1e251c0128023024617c40e18b20a073253439c8949001e004c00880210c1e0c5416c895106c200940118c85024d409e16c8951129a018c0098011001e0ff41ff885b10b224b435286a70d36409a81bc299087e0efa81acfcd024540c63298bec9f670f6422b4ef383f63bca731c3d71cc5094617a82150046009c3a4825104f2) (ReplayFast.packedGroup 6 0x4243d88fc112763f4c4b28fc512513b4e76b85ea925325644a3895b095e004c008800f01aa24a42ee80df0b823b4a7e2c94712b612bc4a2894101aa17842ee85610cba203c7e28b2a9fa7004c007801112760424031843306ae0d5407e8fd312b20744820897110ca216424282671fe141064a3895b0cb603545784fd382123afe2198f888f63254c22d8749002600440078f1300ce04243d8835701be03d449d86230d863afc7c489649d7f019c22789289a130bbc6844929928e256c2578c4302120cf44a280d50bc217740858561101e1714832815f16563afc1008af88f63251c4ad8953095e004c008800f00ce042403183fd084e10bc2188433029a025c4b2884b0d021ec44b88fd3125218fc335895f0c453f4e2e086850bba256406a860f12911ec64a380130022003c3d88b631252170432985d89f8f21d42404f7f83fe31044088b2a88b741044a9894712b6042401180130022003c013876308b6252c13d82350472085449b8ba10df63dfc4b2872d06ae00843e480fd012e1acc42f445b88b6254a7dfc7db1091129625286ff0e31363e4a0831b0632220222dc94712b61d8c4a3895b095e1efc0ff8b2b101e177406780d71f7d019e033845b12a5019e4a880130022003c789896b1b1e3f1c4978fd312ca25540098011001e0c0c014802300ce414429385290b36182c3098f9f12b216ec49d87c906fe16241fe885ea0a3251c4ad81090026004400784c709ba1384828893706aa08546784fd392a2004c008800f1e2625ac6c78fc7125e251c4ad9063098e32b47e98020a0c700a401185270b363e7c3e487d10e7a2572828d0510211116e6c780130022003c789896b12a2310c4a3895b0212008c0138763095e3ddc4a5827b047209fc49b82f50df62cac0fc820120120354198894908b6418a5e0c0df1781405e0dc810aa01325144a085dd0bc2204c71685611cc6226275ac94712b612a425881ff128a250406a90171d6a0ac412f4fe1928e256c0ff894512820cdc39c80d51d693dde4a3895b03fe25144a084af16563a8c40788110e021bfc2b085dd1cc61ce47184d8f9886004c008800f1e261d244a3895b12a204246c7892f0f0e07fc18187a9132a096449f892d042a0d5421d8439012e1fb47f04d8f9886004c008800f1e261d244a381091eee24dc3c2907720da0d544a3895b0df604240078215046a1cb45d087c912ca217c0d29009012e1acc6c750778026003c0088f77126e251c4ad8951021201940128023004e0ff48308275042a0d4c5d08965087a253c18b83c317d611644a481ab1a5d3dde08480650046009c7bb50758cb63324839c8131c4541c621e8858a0df103c57d504d821218547e0495f8212109c4a7895912be3a3a7f8c0111fe24132835c597012d3ec64a38fb09887310c820cf1312c13dfe011802704f608544a3895b02123f1c5d090409e27251c4ad8013001e00443dd8f129e0b1de47bf4c439e0a310c4ac837d20d62522836c357021141ae1af837b1296257c83150698cba221c3df889c92bf04247d680630026004400783fd0866109c2178965029a025c42588490d0a008449480f516c60d644af82390fb624da831c10920bf40241ab50498782403e32d88369f9f03d430785ee88b70424012802307fa0d4c7e7845a9fc31d1c27489549eef08e4683906104e9310e6218f0586ee2542621c0130022003c621837d1275310e08480231c0e255255cc6191eed251e0098011001e20644b581090046251c30085f9129225640108e071fc225424a3cf0500260044007881b12e2018c4a38093157224a40a7865317f6310c41b4ab98022003c009881b12e2251c807904907c215243e18ab9042a25144a08029004e1f0441a87230f3e227473f87490f921cdc49b872d20a71c143838886a093152441b8647202b18ec6d4c5970f3d251e0098011001e20644b5881b12e2251c4b287c31fc225e455c8215021225144a08da90cca198c57c9015012e0b1c12089370ea61f445a487331f0a211a80ac00f0026004440d89710ca624a432d89590c8e259478281090d3a18fc0a4819d129e0d5c1c388849b530044009800f1fc225e455c8f05103625c40848bfb106e24b41e0905307720b9c04b8d850292417a4a3c0110026003c40d89711fc225e455c8f0502121eac49f9049128e025c6c2893b01aa37e4010901512523e248314947801e004c008881b12e2251c5fd892d0f5624fc782810900c61fc47fe885f1b522ff45cc50498fe634227f0c0130022003c40d89711fc225944a38bec9ffb1fc4357885e928f2ae4782800f0022004c40d8971021200a403380270c8e196c329895912521a6c42f89470c7e18ec1778591033a153c1ab87eb0e4609a41224fe180ca018c40d844f07f62ae478280130022003c4b88945128200a40138bed0f861f0433286530e4622644948ffd081e1014206892d114a0ee41db857102920b9c04b4ab992aa003c0088013103625c455c89651e0a04241aa835f06ba037c40c896b0e1e251407a893b01aa18043e1810b1fc2199432d8663113a2be446688c320ca06fc22783d919924124833c33b0632092c1015065830a061c4254fe180260044007881912d6206c4b88f0502120d541af860101aa25144a08bed0bb620dc4bc881307c21f045f183371c7224ba55ccf050212))) (q (q (ReplayFast.packedGroup 6 0x6bc36a50878c922722842c2b108ad420e0b28334a1030d741348356a0ff118442c507d82960ef26b2c3e11aca0cea83dc9690132227444c888711620c6483cc28903d141de0a5864297f3029c0528bf89edb27143508f6ca0db194c62a4c75862a0c5c63a89b4a0d70f6419a4e8586323a12831c41b0fb2213282fc12b025202fc0814c4186f63102828c0a901460184295852d0932130a827c71910220cda826c08311ae08a2820c4b920731e7c2ca849ea03317f461c500986b2413c1ab4939911e24e2802c43f0fe6217a7fac2cd1e7d0f4e41b87c107a622627f8c4a30bae0cec19a82b503ba0c6c5744fe18f7628a27e9c6ad028e18fa70fc5c71c3d3f460b4814e9f8b0c8c40a4fc1846e1cfa7d8c7ab14593eb621b885a9f2b21947c1c7f7086a21627bfc9b5002e005400c8974859f21245bb9065059e2b3a7bcca5b148e33ac5184f7789b600ea7a5d021063e221a78cc7131f35322620a8ae119120d1a789c9ad002e006400a893a9def0c545d34ed7862a0d841a34eb5836e197436a428394ee0a0c51c446187820ff405380a307d2118421989b9136a339466c834703e607fc10a827513613ab61808afa9a7717d41af824b09e634ea74fc7eb0e79003e0078f948ba3003c2e84e61801e3de2729c00f1d3d365e0078e609b23003c756408d801e02326c7c00f1b21022e007808a806f003c01b408f801e023a01cc00f0071352e0078d968077003c01d49a1801e268267ac00f19e92d3e0078b4e95ff003c57f406f801e01ba69dcc43135a343e30989c49a130c5440a4c4392d202645d9c0d50372009c63c81111d8a224c0224ae7903627824b0c17b02de0eea4afc2c1062125760b6814c92b71f243a342a385460b124acc2bb05392546007895092ab0d9c63649538aee3e0a4a8c7c90fa2268449b494b875e25260f0822a928f12c42548ae68dc703541be8d3b067504261c384271a0d00a60078039006e0c5418b897519aa24b2013c1f906320cda012c43300470e1c1ad401381aa2502008c0fd06ad003e013802912aa008c4b0835f0bea004c008800f209a24ec4af8bb306f20dd449e89591296343c4bc402386be17d4084802500460df44a48ef712a900a601385f5021200a40128023002600440078f1312d617f430085f9127a25244ac802101ea048c4a3895d09c217c43718524928f251c4ad80130022003c789896b004e18044a481090bea00847e0838d125e07fc01185f912b2381c4a889530baa3c025d9c1090026004400785fb129200841c8904c92bf17d408480130022003c2ff8fd11291247e6a58746812f1fbc7f34027812e2574084891f1292004c00780111886009c1c48951072225ac4a3895b071a24bc3b28f77127a3acc4aa494f8fd621624a2c19d0201247e4a3895b004e310c08480130022003c06a891f12f20e2c1c3896b125e07fc19b833b10260c5c2ed82b7106a3c6248fc0d5128e256c6218c79123d25063b38f7e923f03544a3895b1886247c0ff894712b6251419b833b10260f5c4a785dc923f025c4ae8c43129603544a3895b128a00a401180130022003c68483371cc607e480484b1095e2be449e88930ef6008402284e1022214a40dc860b12b1025e0138c43128e256c08480130022003c04b895112be092c1c6893b01aa31e46848337001e004c0088109004e257c04b8951071a24ec4a3895b1886092c06a8c791a12398c6648945128207e474a9009128e256c4a284b1095e2be44468893123e011408881b91766199a684c0d5128e256c4a288130bba12c425784a91b1e224444c80450366044263cc3d504020cea55cc6ad0bd9259627685f283fb0bf40fe825892bf251c4ad80130022003c49781ff0ea2025c4a88c431e023ddc4a9855f09523ad46c78fe092a7251c4ad81ff1e020cec19b82b707ae251c4ad8945129f157c2548d8f113124a61e08fca812f113c0098011001e009c084838b12d60e2449d894712b60e1c49781ff1886025c7d880d5066e0cec40983171e31116e07e835c812f0adc033c0d5067501964218884804f3ec401340639a120912013c0671886251c4ad80130022003c4b8895312ca018c494893b00ca253c18b80271e9624ba013c94712b6042401180130022003c013827b0472085422d4065802600440078067102e25ac4a3895b12a62594494810900ca109c5ce898507d20edc1aa819d05ce085404b8d1108fa0c3c11c845b974224da031d03900ce254c4b28011001e004c22d8c43021224a44af8ab900c60ff4213894f1d1e1dec5a4893680c7018c0e889530026003c008893b02120d547298c79129d394e03283e9076e11f41738267061d31e618b8e8f17d6099c63c4ab980ce0424218835701fa25524a9c1090866322c4a981a506ad257e0338871188624a44a3895b0022003c0098109012e10c40e28355090212141e083e904ce253c729892e812f116c04b860b12a9025e03388710026003c008893b08b6310c084895f012e0d5c06f80d5200a406204bc871021210bc04b85b30dde19ac7fa495f8d0231dc08480290046003c1ab8355020217a434f8525012e1b8c17084849253116c03381091f5a254c55c892892a704242198c8b10ca0d5442c82ef20d524a6033810912be417a22dc45b12a91ec60a6863e88b7254c22d8749002600440078067089e) (ReplayFast.packedGroup 6 0xdac65187c92126304465b85ef09c2270460990b3188d07de4e289dd1b8a304420289b9081e328c42286c1139a0dac3e4909312d2026475a871103ee27042578e2b1fd6167c5b841f78d8227341b58ca30f92424c4b4809909c22e4c3a3877b042a26c43eb81fd03ee0332388c711138213845c987470ef608547e189b08e231b044e68087010a02242578b2b101e204437e87110bba276432480c713921e843cf829b0a96245484a80fb018937164e286c1139a27741b58ca30f92424c4b480990bea3cdc4e090a9135a03d485890b307fa21142078eb506ae0d741af838d042a26c40fe81ff1b8a115412c50b3895e1b044e68969013242cc2f085dd0cba203c4258b7716561a2c15a8e92a16712bc36089cd06d625a405280a30132031c090838d136207fc0678719094a1c044258b77110e1a2c4544c13895e1b044e68969013217842ee865d101e212c5bb8b2b0d161b246098e92a1631f6465150a993ba271479b86c1020a188a79bc6c1139a0dac65187c9212625a404c84e11726184c3a3877b135a08544d887d70fb20e0c181837f03fa09642078f36a1271d243b290929947328c85490ab8eba2772651cca3108d32de36089cd01be03d465b89ac99471b044e6836b109210144dc90a913ba0ff44e28b1f010e021404486810d0a272431f863b029642ac06f80f5135a181c65150af8a964272856c6fb0e5942ae2f9835d098e127410a8733122a33fc4ea507586ea41d2854c6c1139a205c853d03513c1429637d875116390dae65f8817136a1b0465f8b1f06d626c41b4840b089e210c43d83031d42115a851c40b1dad428613f827d03d6084284fc681177d4276042805d212a006c14d814ca12b021c02f891502960a727dbc685177d36c624e84ec86d726d420586c1139a0dac4ee836d1b6206e422e8807178626d26d8c40b13ba27141258db1138221243e487d113aa3b863bd8b929b631b044e685f917561d742d584af0a0a13f40208891112624146d88b4909a936c625786c1139a17e404c8493094a176415a8e4486d727141b589ad07321854846436b936a102c36089cd12d202642fd81b906d62efc344868b08b2117415782fb159e391436d83d71b61386e40b89e098d71f644064c5382be1162386c3d9062a0cd2360c6c10e1a02a40528087010a02242e089c5163e272430786970de11b06386909d0d81312e6648ee08d83314c84f8c4b137a3edc4f2870d0d82278405480a50146021c0428089138a2c7c70386f1212a26d434089c90ca6176c0638e1b0255314e84f8c4b137a1b044f08fb713ca1c3405480a50146021c04280890bea314c43989dd163e17f44e286f1212a27047038681139226d432985c118d6386e4b4809906be0c547de88370f8618ac423906307c2386a635c0a9014a028c0958129018e17a463585dea13f1b043e089e098971c34625909d8c1e271284dc3dd2133199441b50918cc612ac2ec4c4b9f6e2794360844f0e1a02a405280a300be01744e28b1f0de21a045df884b136a03d409183fb1a66312a846c0a5014601740958129017e036a7dbcfb70e193fc61b6834c9d5b0bec7564fb7938a183c05480a5138a2c7c35086f0994332843154ee98fb2211a666c1ef077d33263ec841b1091323615a8066988b0e1c683486d87063322386c70d13ba33343608cbe8e1b26b43008b1f138a1b044f089690152029404c8087010a0224386860b0de21a04350869713ca272432985c10bb6034c2ec8fcb1e9a18ac423884b0aaa3112386c9ad0e1a27044e28c8d1f6e1b044f08ee9106e1f04332886c9dd31b044f087c301aa021404380891392180458f896901320f841e789b90c7e18ec0a588350f561f042ed89d9113238b42a58ee89f6f1b044f08f6d8b8241b2646c6010d8227844b48099010e021404486810d421a5c4f289c90ca617042ed80d30bb23f2c7a6862b108e212c2558c45856e062c2be8fb690db18044b480991fe22cf2386c37d13591b0662e86c110da277443180a5191a02a462286810de217d44e2860f135a182c4e0870f095e1c341e08b3c9ccf152c31d4ac58eea2b12628c30308bd1b0661d8f6d1036323405480a50dea274484686c097df1d1c39e82690f191b0662985f5191a21041e080a9014a1bd404280890d82183c30589ad138212bc59e470d991a2744043808501121c344e48bef0d0231144204bef991a02a405286f10bea2714307860b135a27042e08e668e1b32344f2909510821b744388c4517de26f4386863f0c76152c64c89b90296245414d8c2f076d1c36646868113a2300c3c78871137a25a404c87c90b0621143ec8c510f42152c31f870d1372052c84850978e561ccc3838228988b27946228c5ca12b02a4052908d0de132363358c8ca1272e6c4d8508d8d2e2712622cc4513893ba60eb8914988b31142fa86dd10e226f4307860b135a2704425908d13b22c7c043808501120ff42068405081e26e477489c90c7618fc41d854b02960edc848c29b12293ba625789690132170442385dd193a1f5c06986511dd22b3a622c871137a2c7c3ae80a9014a1bc44e2869718222efc4258847136a0ff43e889d5188a0d7410a82391362423e18181ff04b13116042805d01f6053c41d8c4a98230db46228383182142363c78c02a1171d8c5954b3d86fa2fac06a8b3ca113)) (q (ReplayFast.packedGroup 6 0x29405183150696037c09080c718852e965d289b9132a277438780a7014609d40f9831518560ff44c08d3912a930ae05180a7132a09d40f981f713ca24e465f8865137a27741b681fd135a0294588c34901be2c440904ba583ee279449c8cbf10ca26f44ee836d132a029c0518ba5063a0d1c10a827503e630124cac1f713ca24e465f8865137a07f44d686c1139a0294051835f188e26e44ca89b5063a0ffc1a480df18ea26c41e18c09066a06dc0638123185632544e04c7584960e6a4cac1fd135a0e344ca89b0988f0d7c85581f713ca24e465f8865137a07f44d68c47136a0e3421e89b103fe0c0c12c821518e9311e19e835f03ee279449c8cbf10ca26f438783150736092c7318c47192a2704828877b196e275259acb350a4932de37d831503ee279449c8cbf10ca26f44ee90ab1cc607f44d68969014a028c04c87bd0f7e310c44e8899018e033c09180df06963e7411287d3110e328e266872a992b277436089cd0bf242ac0fe8099095e16ac2828f2f0081311e18a81f713ca24e465f8865137a2774855835f1cc61b044e685f9067a0e6c12581fd01321ef43df8af9112601046158b4d138130ae0fb89e5127232fc43289bd0d8234ec4e6493993ba1d7449c8cbe97eb037c5a3493993ba2c7c49c89c1185626c40ff8bf5188e26d47508954988f07f44d681f713ca0e245f84bf583ee27945fa81ff03fa26b44de8c47060626544da82591372085421e8c7586ba316607a89c4985707f44d68c2b07260e344da8c4783ee27945fa8315137a2c7c4b480991cc621041e08955040207e43de8713113238b440a4c439cc61b044e685f912d202640138c79066e3a5432c8fdf113130ee1188354985707f44d68c299a1e4232610c2491827006c06d4ad587fe30aa49cc9dd0d82273430185ab163e07f40fb89e512d202642578bf50a0a1efc42083c11e322cac0ff81f9008222444498e2d1c8a1762230c639077107f665f8c3b03ee27940fe838319ae26f20fec4610d8227340fe89d50c0e03543a586fb0f921cac26381f713ca2c7c49c83c11082213c43289bd0372042c06f85f3138924e606a8b3d0e2e0cea230c6c1139a181c4b4809901aa009c23089c1095e2bc43de87bf1841118623084f30d8227340fe8607103e07dc4f2870f163e02a405187a913b21e7c1fb85270f0e092c62189bd10ca41fc420446183fa27540fb89e5163e1d2c37d808900c2131c39587cb13b2271423084d90f4224e43cf4461811236c43cf41fd95aa07dc4f28c030fd61e3c06a86c1139a17ec23089c103fa0414387881f06fa304c3a4877b136207fc3de904f0676318c12c84a9055e2044409831706360be42ed865d20f5304e36080a90146018439e8b9309b61884261852c96eb2194223446188c22b5660889dc8c0b021c02f808900c21fac3d0879f0e7e1cf424e82331bb613ac48a854d02962dd2230ccbf0c0a26f40fb89e5163e219466b87a910822764230894e8c0b07dc4f28cbf0d8227342d58605010e021404481b90db61b6434087a913b21fac3d0885f07fa3ac44dc8ad5210d07f660181fd042a07dc4f28c130e8e2c7c04480610f3e1e8424e84eb12731534355909d0c7d1fa649c87e8982707dc64a89e4980f10cc5f141fd842a07dc4f287a913b21fac3a384e1138907de0fb8c11215507de60889dd03fa26b41be81f7136207fc4a58c1113ba07dc4d881ff03fa26b41be8c630d8227340fb89b103fe07f44d689690132204418d83190e32157c25490691c45252e4098c6283ef07dc4de870f18260e8c4a58c07136a0e1c3928c93163e1b044e680a70146021c042805f00ba02243408685138a272431f863b029a006c07d82110bda17cc13f85131b61301e60889dd18260c5c4a586fb102a1b044e68c4703fa26b41be8c0b200e25a404c84151b262b841a48b7f0d0a355c3ed8c07159e123c45d88d90e32062476d83ae92971b044e68c1113ba304c62381fd135a0df46059007062e092c4b4809913aa30a44da84151b262b841a48b7f0d0a355c56788a9117623540c4894a985307dc4de86c1139a30444ee8c13188e401c18b81fd135a0df43878969014e028c04c805f070e2fa4614877b03e608444e08337094a075c77680c915a1311e3608b6d1399304e60989b896db1a245b64c13997e092c0fe89ad03ee26f41f48913136a035418a8c1113ba07f44d6837d066e080401390230d82273430381f712d2026476288e518263b3c18285a30fae2032609c31520c61f6469f880d0d8e3f5a489c0a7014a0e1c213847c83fb07dc4de81fd138a311c0828c1113ba1b044e68969013231644da83671aaa304c1c989b103fe0cdc06b80cf1226205476488b31186039c0dd8f81171a2b3a609cc1113ba0d9c0fb89bd138a311c05380a50146304c0f981ff136209d410a834706960ff406f847d1a6e048262cc9c518221b040fb89bd10861c3c05380a50146017c02e838918b203d40908613173a036c4dc801b1d1e0844614878504fd311e63a83151bfe26d2609c315014e02940518955066e0f04063847d197a04820fecc1103fa2772608c7bb1c3507de65f881703ee27543e88ca296e31b044e68087010a02243408685139242bc31f471185620adc22f436b8ac23aa20fbc9dd194607f43ec81f683fb1b042fc89cc83ef27144ee8dc503ee) (ReplayFast.packedGroup 6 0x1ce24d6c5f71c5526562cb8d9e92d31c0c61649538142254a4acc7eb0e8d25161c38fee84af0aac12b491585ce376a489c58d1b6123fe0f689588e43030c7c346c18f562a92294c5290b0e14b22f3c05d002e005400c893683ef017400b8015003225e2054c7a9155d029e5e680a2814b030c4a240a380ba005400c8017134102665188817145d021602e8b8e80c3005c6cb405d8d8227340fb89d118b207dc4e8805d18b9017e32d8e2280bb26f40fb89d100ba26c457386c1139a17e40fb89d100c227043c080a7014a028c32d805f010a26d418a8099135a0e4c13f827d03e6085419b80c71a8a34ba04cc1f713a2035463185e1011307cc043c4a10e4502165fd89b917fa244a02fc6c1139a196c5fd89b917fa2ffa02ec9bd0d8227341bd805d180627842fc86c1139a196c03089c103ee274405480a50146017c39184a11856176406380d5138a204c4d686130a56315c09184e1136a037c63e405f8d82273432d8061138207dc4e881f30e42017c4d68ba51389017e36089cd20e6318a02ec089010e01844e081f713a21dcc4ea805d13ca20043e88ae70f56276458f8995108d017602f81f713a201844e0837b0ee62754125881f137a029c05280a300ba26d41cf821f062a0d2c1a380df07fa02144f0886509060f0419a80c71a1e048a042c1f713a201844e0837b0ee6275436089cd137a017c02e89b5062a087c1a58347031e210c3a4896901321f0c2f387c111f22c7439987051ab6016c57c890f11ea133c040842280bb07dc4e880611382021c04287730d822734125809900ba10cc1c489ad180627843d587c31ab6179c3e089d91372227447f847117320edc14d824506ba32940808915029e136425b898c91ff1b044e6860703ee274403089c106f61dcc4ea874912d22fe442c83c10f923df479a88870e0a1cac2458b3c8bcf1b0476c89cc80bf07dc4e8806113821dcc12589bd014e0294043805f00ba23fc1228c11185226d45f885e6985326f460881f713a201844e0837b0ee627543a48969014e0294051809900be017410f831506960d1c06f83fd031e11f424283c110ca0cd419989e107f2031c05681fb03ea0e8c09087c111f226b458e80d10e0a2ba2608c1f713a201844e0877313aa1b04125881f13ca3a3c3e889b9185e1b0405380a508fa34ac24248ff83ae30a436089cd135a181c1bd80d518563044245855f01aa01840fb86c1139a25a404c84b311fe240c71688811c460c6c32e833703f6016a608c1f713a201844e0877313aa1b044e686070e92300c4f0865b18222f8462a4c2b8d8227344b480990bba178440986590cba38e419b4c2980c230a44e04c118f861b044e6865b12d202643e987d5100a1b4c36d8187036a3c3258ac41516fd27761ec860586c231b217cc3c112a9018636089cd00c226f40fb8c5913a101860fb89d11032018460189e080c3277458a860509e601843d589d905f21f2456584bc85f31b044e68c470f5627643b487c30f821b044e685ab089e20346ad87690d8227342d586030c0a128427e857f098e14144b48099010e021404488a111322be446788e911260be44528f85060a1a1c0c8837b1cae093c4e489c5069a26b44da80f5168d0be6263876903ee274417c82cb136201041be8c1113aa1dd474f4c1183ee25a4264872d10221c1c101888116e3032419b4b158d8227344ee860312d202644f28d5b0b561f043e1876916da304444c868b114a2c467fa8c6a8dc7126c25e460583ee274440c89dd0ed207dc4e8881b13c220644ee86c1139a196c621872317da26f45fd89b9163e271427987ab18de27643408605162a10b442d86e3076e30ac4c446e383ee274439181f3078211c43718955135a26d407a8b10962b021c04489e5100226563d08b710f3d181636089cd03ee274440c89dd10362784301865b18de16ac36d81870f5627643e187c1163e310c279896901322c5430289e5206a1a244de8d5b132a22644da8cc911492c5639286c1139a07dc4e8881913ba206c4f086030cb631bc2d586db030e1eac4ec87c30f82310c39181f312d202644d8898906f61e846b287c90fd6016c7cf880d13ca243c17c8689162a3aaa2f3c4330bce31d621e8354988727140fb89d11886317640c89dc98871b044e681f713a2310c4de8c599036429a623c65b18dd310e60189e10f5627643e187c10d822734301881f0b5613cc4b480a7014a026432d8c610db62fec34081871372310c4f288750d12356c41b8af907822b3c24187d9185d310e36089cd0cb6207c216885f0fd61e2c5fe8c2b8d82029c052891308fa0e4c65d8d4698231b044e68b6d12d2026467e86d9108e2be48328eb6980707dc62e4be9803a05325d2c0a90146184c296499583ee274405380a30eea2fa249cc0d506ca0cd22f3c3f908f907f63448bac83ef30440fb89e5127207f44d689950bce26d46018c591623021c02f835706b2214421e8ddb0f41179e0fb89e5127232fc43289bd16220ffc4dc83fd174a26c418189dd06da0cf44ca90ab03fa26b405280a3010a0c540ff87a904b2255419b89d9042a087c1e080c713aa048409587eb0e8e32942f3810296232e944d881f713ca24e465f8865137a27741b6899503fa26b405280a3062a07fc5884ba583ee279449c8cbf10ca26f45d2821513ba0db44ca81fd135a))))) (q (q (q (ReplayFast.packedGroup 6 0x29a862c3ed07d601ba861c7bb14f943062138354a10b0adc84242ad85660ab202ec369063e085c7f2400f80ba003a2e8c05d0ba1398602e8e609ca701747294d9180ba364200bc05d002d005602e80148033017400c4db780ba36da67cc05d19f133d602e8cf4969f01745a74aff80ba2bfa593c05d164d012602e8048809701740254b2180ba2c82037c05d00dd42fe85e8aa1102e2a7a85ec81b10322aca85dc5c30b8a2b4a85cc05d076e0ee4149814300dd42de19983370e3205842af889ca16b080415b8332a167017403080150032005c01d8740989b0e3462650b185860842857c38d1bf942ae1ba8f7c9dfb017400c8efca153220c57c83190e71429e42c89d906b94276513821f1521385e1b68e16a12b1bcc37b856b0b71424e2f585f30c2603fa320c05d07da0fac1d8806f15fe150c3204eff80ba006477f4b1f80ba0d643a18b1f0e7d42362c890878c8a2d1c31d907f82de34ea6b4c1a71ad1167e265859f0a0541ee1778242a0eb102c42650738f4a1e7c175829ca0d3017400b8015003224b2831c2e90539414604a82990aa115362c6849d0a994106336863ea077007c2a3829ea02f01742a1806f0cda04f431f4b3b8ef62cea802c0fb06b93fbe1038da69fd71fdc42f4d3b833a34ea7efc1a71e6d313e2fe8763189d3e363b9873e9f0f050c1de4f8585261e827a5c69f17d53cde0cf863e9e5f22b44644f1987b64212256c5a7095a13f2786c1cd0ded385e1e4831d16ca1f0c5bf83ab075215840ac87ab113240a40f08e169da7011c3104d8d8c5e18ac0c68d8c9d8b0a041624eb798ba0d72754c0f901153a7e0d180c49d2b105c5c840eb81d6022a72bc38b1c5706940d383569c3708d45f140b9817204d26f1c23304f5376e1fe84849a8b18446a24dcd83d63fcc1094dc58fde36226d8c54b09d5367e2b3854e9a8b2b7c5734d2b8f76294a687ca3f03fe2812636c1a3088d2f36322863b02de0532573c819102e17ac2f68d37104234ac64a8caf179a1634489849d0a5a351442f81a3010a2b9c65f82e905c631b407780471a9607c4109806d1a1e153a636c05d0bd612742c685ed1a6e20944108819102e31b40248721003609dc31f82110ace365e034867e9a8b205c2f585ed1a6e34ac5e6849d0b1a21a44f288511a8a02440ce87fd0c7e1e7432383bf103235965fd8d478f7628fa6a2ccbf0fe60bac2a7806b00da159c1fd863f076e34ee061814c9a6f017442d8b1f10ad34ae4f28cbb103221a467e4d0f90be1e840d182e9197d33f63dd8cd797da294a661ca67193f1d7c25785f7193d32fe02e80151cc132f65488a5520ea27e265dc65b0ca62a02636c05d1cc2352c63680fe98fb03bc06d812a8a23142c288856e98db2b9c6d94bcd8bda279440c86450c760674061816f029a01746c48b5f199e40142ca80191a95279640c881715422aa45e68a9713ca208c3a58c6d18fa29b42fb84af0b563b4c53e4aeb8b8607e45754c7d902e2f344f28aa918da2a5c410882310d2296c63e8a8b195e206464a8aa10a4614b465e858d093a13c42f68cc30c7e06740618b8f006a32fc035806d029a0fec65d4cbf833a2e3c2a787f3197d330e41185ed102e21a452d8a97103e159c33f854f197e21443f9879d12c22e3c52380fd01e60f0c04c89ff07fe35fa65fc85f0f42068c1748b8e997b191431d8d7d02de32f42ca879f015132f653e85ed09b206740618b8f029a00d465dc43f196f0a541db4caf994a191431d816f0ad619fa652c5850ac616ea64ac3f70c8a18ec0b7856d0cfd31f640c8817154231f42f58a7c98fb32545188a7d0b8219247078c7c992b1d2c37d8c9510be0c541fe8361195e29f264ac4c7186d322607985ec98db206440b8aa110d2296c4128a970df6207c429884f1b9a1acc35586b5171e2a2c2e08c6d06ae342404c4c6d8b82192406f8c6d18fb388c4ff4c6d9bfa02646618a471fce02a2635c23506a9317e06a8375202d07560e981d502e2011c0934c1182ee0fea5ffc2e90f41279640b8bff15522f3454b8c11146227946e64c5d842a42b2615c443185127966218ae710b21fcc4f24c119032205c550831514fa30ac6088a1906c6317a615cc43102e30ac4f28b8f18b310dc2208a5b0786291a615c7f31856216452384350786296a608c81710322a8453e8c4318b21fcc6158859148e10d46088a5a98b3205c40c8aa113ca2e3c21b844114b630445234c438d6630b63f8885693cb205c42d89e50d6a2e3a615c43f18531fcc42c4c1187fe3ac44ff86151a6a29b42fb84af0b56304426385ef01be330a608c74b09f9300e1cb848097ff206440b89d097f30bc43fe4bf18d662fae26e85ea979b205c59e8a7c974b339440a4b8f80ba005c00c801512e12cf64338b3d16e52d7e3cf8d88967b017430686a10bda215c2f58b1f83462c82573c05d088a110c0428017003200546a58e6110560d624f2c6b310b6217c411903a93c3011c13f49d985de01824eac0fd0bd9018602e806093a302a455049cd80ba1ad46db8017002a3dfc01c803706b926f618e8c88892b203c24a47fb849626f23fcc37d17d519ee3fc80950ff519de33b806b0cf50bde6f082f6938b20447a54885849622124e0c601167926f64218b5e93731d6c58e40599086016229cc539208126d618b8f8c936302746f1473986e6) (q (ReplayFast.packedGroup 6 0x46fc906c6ab2281482e8cc8a9aa41312f45ed83f7003a481e32291b382de067c0a644bd8e3646cc25e83f70f4a0ed432152058eee20028d9c71b236612f28e6ca49062e0cd28d9c3f72366480c80a83f72399480e178879e897b1c6c25e51e7961a479c31d503f802a163c83b424da07e0932900c5f30bd6185439051ffa3d62ada8fec7ff014547e68fc8a468dc7159437151fb948e2adc8fcc7fb143147de522806515690a0e5118283141547d65488a93144e476450751f380ca28e28f8c7ab14ad312618b8c48a3df019442a51ed9d1e29228f5c7ab156147a604a8446a3cf337c24d808ea3cb0d9c51951e38d5200648eec0151a95475e061810097d32abc3ed8aa8897b0fdc5f489d1076220845f483f713a218ec1d8885323ae46cc25e91dd10e2190c0a591e3231b463400c51e38982363c28c8d4aa3bb18ec1d88853236621ec34c91dca3c3352c6c743b1876221022dfc7790b7d477e8bd8970a3bb006400a912aa3b70fdc31d51d9843e2bd28ebcbe907ee0ff421f863b0d0246f28e7cac3145e0d8452c4be987ee2fa48e791bf0c75475674791d3948647463d48a3ea39f0fdc8d98ae3239b190c00c8015134a130a5f4c3f70c86274431d8be9237d33ce0b68d3a97d3024421a8853108233cc0b68be9098546c606091b0a3973c6c55951c981861c848d8812aa38f17f453451c18982131400e89a48a2f145c2b484c4a337142424c84c0a31f0c0c52944bda31e007c8cd91c10e3e470c8e380170292069c31e8cdf0a860a6c25e87a10ee620028e3c2ed238b0a540f851c3887e110400b51c1a336463c1fb863b034e005c21f91c087630ec432151c1999e46fe34083fd237b212c88851bb9c2a2a7a8cdc71b233546e686c8848a36f29143fc89ea97ff0bc45ff519b803e130c1fb806b233546d67988ab6a337466c8d9c1a7033e18f28cdc01b233546b68d68e8f1a8d46c60b5814ca35f3a3c51c51ad9d1e291a8d5c3171771463e38d918ea3531eac5594171824e04a40b880daa34f2a445208a551d6227e28d2cab3155e28645188aa923471f2c8d0c7031371467e3d58a92a13b427450750178866405a8cec5190a1217aa8c7d18f01260fdc00d801f098601ac8cdc14d0c8546663d48aa4a32f338454e8703153546565578c271551463e38d918ea327333c33d8598a3230c34162518f87ee333c31d918d8d5245028c5c65b151d462637e8718a30f2bcc547518593f61ea44fb5183862a0d1a8c0c315161527466c489d0a2ff2a7c3dd8ab2a2fb1c6c2614f8f87da01ba726cf8f102a106c726517b8f7624c28bcc06f22ef150c3cf5175834606741df4103833a030c08151739552194c54243f980d601b41fc51718e9a42b23efc21d0fbe1cb28b7c6a30d3e445e00b9116a2db15a42b686f8a2d70c2c217848495d72cac73f85e115d617628b4c2910f49459e3f5885e9fc33f8451851658d661ad47bf5163846644828b0c73d0e8e1dd4121515f81f217ca8aec7eb1725456e2f585ed09d203cc65f5159912601028abc8e30609109647d8424a2ab1eec5184de58eea1cfa097c12f1bc9454e1c08e00a2a328b43d48a28a2770fdc293511f8d6a1acc03050ff888a1a9c42f42bd83420efc6b482bd053d21563d58a428e771cec359885510a6213c4e6892f84820d7488f85e91b49215639d86b30d6a215442c84430145215639d86b30fee21544e6473b8e7643fc497473b8036444c39d8443088a440239dd11310be1cec80250ffa1fe217c8968cff225e17ca87fc443088a214487f91010146023c89d8f5386a61d1a497cb9717a2216c8a38dc307fa10f4221844520d243fc00a81f71ea624ba8a7c7c11c21453607a914b87120d6a8a4c23506b9451e22184450031451611a835aa26f0e3489b51438d4a3ffa8a0ced114e944fe1858274a27b1924542513b8032138c6db40f7888a03dc1ae513984722cea89bc44501e20d6a89ad0c314e944ce54191318f522a1a897c4e7007544b607e90e8a25724c4894c7a9127d447e22d835d200a43a488f8036a24f18042fe89ee88b7111422d512589d233e421c843b0145448e4ec8742a2431dd43a1510f89d210c4217910ea23f139c3a3511d870e2d7288dc427077144665a78840a22f005400c8956a22b165c0d382f1002d44468888ab0a22703ec2f951118f522a8a887c017220144363f787ed197d442e466889ca2131ad407e91078e7617ca882c54b20e5440e3d5893ea203139c2748015007543fe11f80170fea35e287ec019002a005c01050fb8482394c2f950f990fa216a87bcb6507563a963238ea4a1eb1ea454d50f38f762aa2188c27d04f60afc18850f18fe2217a877c385007e0432876c2bf061d43ae8658a7ca1d31fd43fb8cbea02f21f442b4db79b6e17ca753c69d202d0a9e0ec82d1054e3a9a873c2e1061d43961c48b9ca1c7194c31750e186260b127d9c63f0c76050c797c54300dd09361ec902908ae0ccc27f824d1d4f08ac7978202859f0f647d9845917da0ac4167815f1d4d437e1f58d66a1bb218c5b950dba1b627b41b689e8a1b70e0c1b88a1ea1b31f4453b488594fe212457083fd14462f8c4428a0aa1af1eec53a4e1787fe385a86ac297002d434e3a3873f0ee613aa868c7f710b1433e20283a8a19b08fc118878aa1971eac53c50c987ce0f9403750c78ee6) (ReplayFast.packedGroup 6 0x45f49839015261241dc973879f109e21048ef5309897a3664230917ca60f333c31c92f0a553159485c512ba3ce18e49788681077e0a4c14c806f02ee4aa4895903ea55324dc6498956a513118497351e78c860ecc3d2512b834a03126e9c6b1029640dc81f41d387361c6c0e98d991ba612f489585098d024a22118c23106aa09bc0f841d39b324aa40a181491ba6006c38d839b097a12843c387850a32146c284923b22561abc34d8017052a0edc1e089d12026074c06d92392337040c0918a7b13824612895d19b260d374e6cc871b23ce374c83b912aa60f18ec31f8565028601ba866c749051e4bf41db8215219a0f94982d1ff2406212497a8b6724df28b42058a568737366425e839b1ae6025c937829b002e4bfe0a483bea4df0e6c937871b1b3245f434092ff12ae2544423517d8c7615948be52ff87ee41da937cd73097a49bc3f585091a2613aa8dec5930b2e1d1a8cdc28f076e0fac4e8439b8e36366425e84c309820fdc8cd806b00da146428d877b20ee37cc31d80db04264bfc89593010d021a642cb89d10e8e30cc69483c107d2074c1cd812b22a20c548de8aad0ff227ea8ded11122a246f420593038f52294a980d1c5047a005a97fc6af2256471439b91d4a5fb0a3c0f852fb84c60bca97cc1ff14314bde046808f011647f297aca55081628aa979c28f00dd314678d8dc30f56295c6288a14a5e30a6c1df52ef94a64bb63d48a56a5d7005c11d91c5a38a005a974cccf011e4b9e3cf928510014b9638d83f6a5c72aa45508a19146242963e890a4a5c309041aa52dfa5be01946a352df948e2aa471d8a30a5bb1f443994c7ba50a405463d497d9422294c4be8a28a5b729541ff8a2aa5b34b4c53e5291a52229f2943d2871551358e4338d629b331c6c6cc52d7898e25a296ac7d119314b4e41b83cf17da28d2968d23b1a261654276529f879e4a7a967c0f1197d30968f692c10f9a309442352cd807e06f2965c6970c754b2670e8e75108d3dc64f88f7114bd4b1e0af845ea58b018465f835a9b37366c61a8a42a3df47bc8fd51a3956a2ac45558a1b234628ca961c7ab13f54b060328a42a57f030c01b4eaf9d5e292295eca470cb628f295dca41080a295295cc1a5033a18f293fd27f108d09c67e38271090540562a49014a56f0a3495ac30905894ace86a9218a56343540f84023806e00e40114da98a9236a2932c37714b93bbe6728a49156e28cc9328eef015e0cd2679c6970c7e33cc2f852af812649e4356863ea55b4aac34e92790c7d4aae2a486990c7548663d089d924322002954c63f0c861abc66f52a78752062c09b52a589922b4a1cec39d04e90ac6158880ca413482453d52a3875a0eac1698286a54328e49488bfaa4ef00540a09276a53f0f6451a4eef8f8620dc1d683a90ac2104c4468eee914f05b4453529d84ce11f26d7c3cf0f5636ba94dca39144629341ff8282a53308ec1ae529795262bd4548529580d20504046829ca52737844e552918cb629ca947c47f09060e4c688528da01e47d28edc5dd02c617628c7d18f142147560518da5134136666cc91d4817f02fc01b4d9997b60fdc6cc863aa3ab2f6c8ed91d50d2e4502945d1111b36474a8eacbdb23b61a048ea920d251315cc88851d5a51213043bd91d4a5132f6c90691daa50f196c54852858f3e0bac3d2528386ce0df44f45281947e2b845145277a4ee01ba93fc7d124fb29046c98a2a9b332f6c26183f700d601b46cc4db98fe636e293dc20503e149e6048880124bd49de3f99275851a1e82939c147011549c65c7917b802e45ea937d1671ae6253c358884f12b21e8417380a2a47348e4936c23506aa0d741c691d6a4d71fdc11b8746a4d3164466f5267946a102c50e526594922adc931c3cf0759498686a87a09b33190c6cc801b20e5497e09e814724be01ba8d8c63b2362190a92fce6b011549761ff8a30a4b70d5c1aa8037047632fa8d8c1a123614966120835ca4af2a542fd89fca4ab28dc3018a3ca4a7291c20a8a30a4a3291c5548aaf14621f6c570524f947e1014529524d948e101452d524b9486101452b5241802a053291cc061197e0d72911c3ff14a5480e3e887cd154946fe40b89d0a3671a642cc44bd8e3646cc91c84bd09361e945ff8acb076a19140d39202897b12f42b684c50a32145c91c8499093646cc8df89d12446492c33d92412282493421480190d521662926caff07d6112c17485eb0c6a0ef2920c43924824502925d23b2281488e8a092230bd549261b38a28a48f0a4c3d251bf834e46fa737ce6f14e9491604b89d0a4871c842f85241887617ac354923f802e478a91ec6ab24762c8442b523b8d5617aa91cc4bd246f1c6c5ed523597fe0a4c919c7a10f4a15244005231834632fa8d9c71b236548be8f98a7ea45b18cc3cf8597100148ae5fd8a44a4530dbc5855207803a152c903522794363bc450052258cda01ba911c1a70d52021400c82f10e8d48865fd8854a43f0c5c3fc521d94861eac523521b85e2215a90cc1f10119482630089f09e1b21ac78652038b2e00628d9d1b3097a48243199203034e2f6c4ca8018a42f351c5235215802e484e5c7801522f5484651f8b6514a533ee67d8a96a41f291c5188a5b155225f450c4dad971e006400b80151b5946fe049819f19be19128d9c4bd07ee2f6c00e91b30c8a))) (q (q (ReplayFast.packedGroup 6 0x412c1e083b307ca0b045e982690072471c95a823525c9471e90191f5046a4b142a28e61a04a18ea5e9d2030cf60bcc97291f521020d547308037071a15145e98100a0973e840a4814b0e920edc14582b925ca471c8408e61006e151431d849f0c8e1c6c23091d7209649728e3c1490296480c8e38846a5cb2e3c4b8854517a629f28e3d2031092064c7b787ab13362a948e3893f145a122400c8cc91a4215c42a288a90c76221c94bc6471cfd47d642487ab24dd47160a58b0d1f420ee43228d9902f6159c33f447788ee3146340857288ef314423b91958292464e7d092e498a3480c61744778e3a11dc8e5461f87ca34a497e44778f16480c0e98749185e187c972814300de31448c991c525d6085469491a5260a0f0441b900f0c8e47d42da84770c164c6223bc6ef08ee1bc28c9c5af0a76464c26384dd232931469018c2f25ca4a5c62852e5801e0ee294bc14b02860234037853f093e1364875519594ee25a453c4c51a5ca0a7c5d7461f8e92480c617878b0cf6074c0368069263a0a2c30f83b710ee0f0416082f3042a46543c5874918a2497480781ab0c8e4a5c98fc6f50a3a1bca98ed203185e3e840a592e5051e07c400b83b7042a0f041f28877232a314492e900f0356191c31d85850dea4a5a972c24515b6179c00c8cbf1dfe24fc1ae870313723dfa56dcadb011d4aa60d192a8a5b3005477e52a982f20312912c3fd194d46be6cc8fb2a2970d744ba4dad97fe34f26ccc6692449365e2f980f30c45319648985f292cb006465f896497bb109c8a54ad787be20da10cc1f5063208640f4471f8a8a006238dc06d1b2d14262fc92e4897b0b0c1fd449b86de4602230c64502960a3c145803b09c612fa151c77113a1074e261846103a615b425e849b22ce0a8c262919d22810a8e24d8461097a130c42d850910ca074c41e8aff22ce217c93487f51fd61c7c3b9877517ba0c4c00f84bf0545142625e84c308c2126c8b3885f24d21fd439a8feb0e36142484390ea8a1319140a48dac897f00640a486448937130c0e985090ada1c6c262877b0cd612fc6cc84990ce2118424d86451a7600740a68b55235d12fe0e9850915fe11842b6871b097e0fdc26292470a3217ac8a04509898611840e9871b0a1236642b684bf093619140b78d3b003a05345aa84c50ef648ba28bc5eb0c1e3192261d2d9102e074c23092d9097a2b5c38d83f703a615b4261846125b21914338801d098a146425f85170bd6053404992e72281145e38d83f703a615b4261846125b2191457f8517097e12f41f5924702921e1c33d859900320c1c95452d98e36074c2b684c3003a131428c851707ee12fc2308647097a3254322866d263a4c3c284814d032a1bdc43592d8a63b074c2b6871b0986118464a866d07ee191400e8509029a024c97389d08a13074c2b6871b08c23254336806f07ee142298dc3d914b14a2e94582449b3b36747575319941629dc53c8a23043e2d9a98bca3916ca2932987cb730dca48ea95acab714b62aa48178a30a4bb1eac911cbed14ad45f6241847f039a0e7a58dd25d148d1df601d80370be1118623081d30c664ad435586a916361df43bb92e7237d2c6e0e9856d0e361312565d0c90775142692389d088c32b2c95a86ab097a074c31a917d15fe11849118b1b09321c6c28486812222366c42387c91b8d4c362b98a9918de29ba95acacb0e364502945c2e7261d2c6e1f58b1a9d57266c5498a2d1aaa3aaa565c46103a618cc5658da9250a1f2491180190d621a0491bc84714fd118691b81d383a6205c23052238d521ab400c520d8b2e1ffa8cdc6990d3a00628c6c65b144d3ea632d8a92984b0edc16f847e8c3f432495a806e841f29942ff89f683a7074c24d820f0c75146e1c3929d17c5083e0e9849b097a083c1cd871b241a37cc32191c10a3614243bd8c248a371a0434c86972222146c3bd8c352581146e3c39239251511860e9849b0736118225ad223147d083e0e9849b0c86050c8be801d01b61c6c1cd8df30932007c25e84a10c3e1abc355869b003246343fb8f9524d61d1c7d4878d041e0b9c17082410a32146c25a919b261a01ba8c6c7850f0e12d403783eb060e210442792a88c3f074c24d864322fa1c6c1cd8df30932007c25e84a1231a01b425a8785262e0f041f4931b02863ea4340878d0f0a007406d861f0d524c6230fc78d0f0a1afc30f91bd047209ac8cd531b83a6126424d839b231a1c6c25a87850d021e346f986992633006411b911117932f243a35317876e4c5614f931385ce0bac3a3518d83a6126c321814322fa1c6c1cd8df3097a01bc1f583b705164632988ca571526317c4fd530f85c20b12986c3c105894a3e43a928ea6170f9495ac28b25694c26517840b14b14bee5298bbf14514b962fe8a62a5530a2c97d82c4a2fb1c6c40e4f3385720eda6e9c28b076d0e6e6f99015250a00620e9c39b03a6205c230c71b13a10e6e0e98d99097a0e6c6e98b0d0c7618fc7d9814907660b0c230882110b511862a48d9908c24c0495944618a92023423087a09ba7074c40b84bd1b324c1c38d92e526150e6e0e98d99097a205c1cd92a90c75118640092050ee23cca1cdc4bd1b32346438d84612615074e0e9839b1b3212f48be871b2612479c2b290c5260e44ac6e991dea61741dc8ef530987361c6c25e8d9903a6) (ReplayFast.packedGroup 6 0x15e46274aeb895e2baa99fc5e10bb2035c60f533d852641f499b896aa677023c2a75105803e441299ccbfb14794cde102829105894cd61c981cd090d4cce5fd892ca6631df407785eca65f29045b28a54a65b150c667496d8cb625b274fd1c51d3e0052995c5430f4931763e48c5ca653052c8e28b63077e1ab414c8014a64f05d440e5325999e34642a190c8a6470b3c837c40d20dd4c8621d843925b14c765b28a4497a7152c5e953198086097a986d0c921714c261a08814a60b027404f845c9dff005477f4f8fa172437c7c75293a5264bf62fc89caa5d706e4303836aa5d3437c57f52e5843a1f9c8564c5387ba314c41b52c5806600c43984b2d86f62cb295acaff1f6547d607d91f4a567150c2b7509987c24262837d09b20dd48ce06f85f0a3ff1a2c06651ef9c8a06dc36d4c0f8fb645c44b48fbf181e15fc2068193010622a446b89090452468c0f18814a34715fc24984ce9df3290c77ac3e91081073e0b481ce9c331f9470c4eef884e0eda771c0df021d36a607d84d900751b063608aa8933b17f451b423194821f6c5214175903608c453f8175046247fc771899d156e29242618bfb0c8e398480a8c7b0a864abc38e8da9222e2ffc8404ee3846205d45558a1b156e292455a89a713c60c5c1bd83cf066a035c0678bfb0f82173c77c8ef4933b08c455b817514922aac4ce824b14660c7455a89a723ca0f3c19a89550f862fec06785cf10fe20524cec17504622ad431291a30f1e267259cc6650cc622624ceca49156e28cc50d836f0f862aac18e8b0b0822278c5fd83cf165e01e43e081f51dc63bba118cb3924662acc0ba8a45256626741188a7a933b276c4cf835f070e296420282ce84634acc91991ef067a2ce455387d102ea2914261884919320ff452c8d811cc226741188022a5672ce455387d102ea291493ccae1145d48ce59c817500ca29128d0c0ed006d393e5208a051486468450e4b3982ea47bc727878100ca1d2427987811672130c52087d1108e1a0438e8e611d1247ca8f8c063251e08ec9194e899b52144e2f985130bd92ce66728dbf00ca25ec4db8a41140a28743e889b9043e33247de88470e0a1ccc2bf8b389c9f47bc0ba84c30f163a248f8871d1cc21e2c72783fd210236a486c8a7d1c9e0ff4423868117f6191c31d90150c7e150c93c92389b5303ec07e8037256615246d48bcc9c9f0c5c72751f1898629043e8871d1cc2212442383fd0d02420451c80fb01fa24b45e6854925653a263c5824b23de05d43a491f119ca393c9298415082e25dc4d98a2b14421f0c3e883cf17f617f43fc8665108e15846f4889d1f222e2c44a8e889c9f212472783cf114547c60ba8ce50f16092c3a4897b136e291c51b8a41143a1f441b388470f8634844248cc91f7a102c2fe91f10cca198c4508af911d2254c928c305101947c63e187d11cfe20dc1f087c11d9a22747c88b8b110e1cac24884fca3df05d48f79251243a1e0490188470d02212464c83fd210247c453e8a4d17f6191c31f8d3b018606744ae81690a3547c61fe90810832105c34087490c4a42bc07d80fd179a244c2f586230d8647c44d189df15522abc5368153099625a28f8c3fd210203f407d8bfb0c8e18fc69d895d02d2146c8f85251a43a480c9288ae11f614aa61b38a2091470ea44518848a51f07bc0315289879e0c5c1d4525d8ff227e28fad261006d1e5610e87949e7b3cf431f512ba192446a81fc84b108e1f4497a5039a40621227e3d30915693bf632d8a6298a340fc586449b9efe179c77e849b1dfd05d640d817485e710ec21c801684e30efc1798149002d05d60e98271207205d473089571f8e36a46288bff034e445a866cbff034e4b6281ccccf05363aac2a185490f420824037880102862ffc978417584e205d46d48c5117fe069c2f38fe38fa22e22628cda925ce152c319854322564a220bac27103a631447308fc702ea25c49748aa9053608242a187d11f6601bc42483fd12c105d60e9827118a239847e392e902ea150c2a4829b04121e847d9806f10022ffc4b04fc7829647145868645246a2ffc2a1854900de4aa400a417583a63984047808d25d224dc40085430fa21e84424829313120ff47d9806f1b3209bc323817b02ea2fb47e3897898a33aac6288aa90fa221241fe91c512e239862a5849f0f3e16549734c519d5639846284eab999e0a6c0f885490f420bbc4004e6182964714586864507fa2ffc3238549109200545f6842b1ce9314662885492072023a628d2e70a9600ec01b8fe284e309c48ff4bd389b2127a138d20318a230bc13844778c7e18ec0a1853f00dd09c68e5871d17a611dc3c092030cf6074c3a49193028605240378e6104e20edc0f883c1042a08bc00b853b0c76191c2b58599098e20dc3998aa884e3050c03785530292480c33d8749052a0ecc0f780170ae214ec31d86471b3215ac98685090b32131c424819304e22aa44b48aae84e3480c3a4884910ea497441b8bed17c609c41f083df1f62344420d81051c2225a44eb8eaa9cc3050c0378149238a43341db83c11cc22aa455789710a7e127c2638c709cc347d4730808ca3eb398404791c792ca43f2730c53f1cc143360a1806f053e0ecc04682df0a7e18ec24f86471b32131c947925d1552412e6388aae97a711dc3c081d3041643347d0814b0292)) (q (ReplayFast.packedGroup 6 0x385214bc2e703de0922007c021001e29ea060c3e915fe0c34730933c801f05d43c38785264e003c0818021154e074c06086130dd903065e986130fa20e4c023866f15fe2d3c1869337267a25ac52280ef024e04a469981c116c600544a29278804305d43c38785264e003c01091990182184c53b40c194ee040c5488393008e1d240e98bd301820a5c1adc3e9169e0fc42a18643236234ec0934297932e274c0828c7b202a150c95785e717fe36b46fe8a41145649f4803836715c210543448e8681830e4c323866f15fe2d3c18685f9266e24dc07781270252031c06081c10bb62d8c40788130bce4adc4a281f314560d9c71f4021804205d43c38785264e003c7688103008e184c57987d1089e092c3a485f90f7e3dbc5d08cad052e131c2cd85eb101a1a0416583050da63914472402182ea1e1c3c29327001e040c02385810a3a14643098021169e19bc95940218fa22e8410a835b2566398480a88410e922e8410a86fb258a1f447b78393089e092c539802100de05440e3894316de260486a827502fe04f417a863f101a1a042d187bf109a0b5c9b44b6f83e21e84136880105e211f24a1c21104ea0c2c23588011f1e2dba010c7d107260c3499b8275130200821adc39315fe0c3499b827513022bb4010c02120fa28e457091b914460ff4076835a8b0316040ba87870f0a4c9c00781030ddb011c0e98c7b194a38dc292458998ae03d423690808b0305d43c38785264e003c0818393008e19bc57f830d17420a5c10a8ca50b7609d42c589810f450ec670781c10b0109c66568297098e348c2dd416b8b5e4b9a081c393008e19ac43881cd0c322f3c98f8f670d321a7482f916b197d003e0078e15001e46640b5887b020605d43c38785001e465c99392ed0496480c3a484f322e208540188f6f193216246078047148609c43098a7884e3431465684c703a6480c33d8749052e166c65285af101a0ec483b86430c76127c17a83b304e247822c4c66f218a0fce3d48a4282d7003c8cc81750f0a18640818787001e480c02393270f52295c14b8c990b6a4314521410382ea1e1c3c29327001e465c081887b108219bc8cc824b008e4bb490184f30e9245c40188f6f02d6184c6078a7882d70a5c3d485bb0b122fac53c4103a64e19ac0078841233205d43c387850c324c9c3358047195a0a5c26386ed0dc218fc2f58d330256048c1c68102801f4c9c0ba8785001e2a9c52c816b04c7098c0b9c7d102e5098e0e990c50cde150c99692b320ee143c24f896a82d7003c52c816b10f6072655387d114b24c9c420937102e73264522416ba64e19ac0ba878503a64dac73092ab255a4b646d688a31489003e0e4816b0782250c0ba87850f0e011c9938625202a31ec6528543218a3e1c1318ee719e60fcc0b9816d02ee003c6b68d2f034a184c35f4cf385860b0413a42638fa2011c1c682971a06184c51c41c982ea1e1430c816b0782250c3c38047264e18940e9936b218a3e1c3e88cf307e607240bb812b02460e3406f8d03146a098c50e4f8793a6265c52a92bb14820ddc18b833501ae32644258b770d8933ce3e882c105862e846568215098e09d4679838d1a0628e259ac543218905ae4a1932702d621ec4204263881631fa0b5c94302ea1e143c3816b04c50a5e3a486fb0fa2130c59a426384c607240358619008e074c73092ab255a3e1c14b838d216e29544518a40a16f1f44820cd03146a2f0c50e4297825204ac65f80d9017e0a5c90c4f8780d63e1c85c8cbf1592112a131c1d31cc24aac63d854300de4ab418382c505020a4c1469069219e07da0b5c1750f0e250c3c28619008e1d244c0826304de42dc0348211039204ac0b580690f421e94820859110023a9c34b91151b66417a85bc1f315da31ec80a87a10a861f24400806f1b5a2ffc152820506aa02348e78ce501563dbc681897b1482287437d90b70e3212a4690888692874c9c0ba87850f0e1d2457f866b054a4dbc4a183eb05824dd41c6937326d94dd6023827526e63b9c52a8c991481250e9b793270cd62bfc15281750f0a1e1c023874926e24dcc1839337058a250c13a838d26db3dbc681897b148228f451a8a1d215a102c6909075044e4db24a1d32726e2074c73081750f0a1d2410a82e7049248b474490ad14ed0c1e4a183070f421e942c88800a6e71f2473a87d10f42290414090cf87860c5c867537195fe19bc91a8f8e914710141e1831711454dbe993866b15fe0a940ba87870e922604131826f05861e843d287c90b2218dc40083bd058e2ffc1aa8d031ede25ec5208a3d146a28742058d2120ea4db65d591fea6d716d49594c0f981e347269cc3fd1a714da60418e8b24a323a49285367952e181c4ff53659522181c4fc5363865a1c629b0c59b10194d7e2f584d9070e44fe6c08c3b23bd2486117913e8ccf016c4908666a09b212440a82d703c641329aec98104e94d6e14d81f0a6b30b0c6d650f3a1e62a6a96aca5b25aa291a9abc60b0bd54d5628785eaa6a727ac96a89eca6a327ac4f68b6513fd4d3e33485b50ddd4d3644c83259c5a0c944404323800e0c8c0ed83a9075a100c09b4f879f0e050c9a5c2e907713e5e00c8f969c7f38fc40a4f65895e3d929a4cbff18d54d1e0968c48a68b0e1c61d8d8100454d0e1e1837708ad4d0618b8a388b0325148f145798b02) (ReplayFast.packedGroup 6 0x479480a8d85222e2ffc70d43079532292418b8aa3216a399407685f903a6269c4f187bd11320744063830714fd0d6e28e812a860f0e4c0238bd30c260d6c0958127038e11ec0778d3b12ae190c99b8f2e83a3009c19b8e2d0e2e1772076c3930e92074c5518aab0cde2bfc5a782a5061a4cdc0e88a49060e121c23f81c117fe398488b844d12ae1524076879f18ba0d62183c7490c8e0c1c1d891e48a431f544028f2d159d0ec60238a7f0c261622183ca990bf22a8c4d389e30f7a0c1c0fc8717267d0c1e18b8aa30df638fa0e8c293060e2bb44ab4173801e00840ba8aa3156a4c9c3c2878710f6373c52e9265098605ca0e7c0cf128d05ce54c8aa3134e278c279824b02e628043038bb282e7011c5558a9915461bec4d389e30bf205cc42083c118f614bc6528543218a29248e683171cca301406790b5128e07e43de933f1132173c440849714fe131c309852482e7269c4f1864715fe4dc473f82a514923994602894703f205ae3de933e804305d40078aa3264e1e1401081cf1b9d00860ba800f1546373c0078175156a4c9c3c28a5d24ca0084500816b01aa29241e191cc8043297493286c31546278c082802114920c5c73290b50f7a2be44618a7f20ae28cc6048b010207060c0de400fa64e05d43c284f30f0e092c3a4800f139e264c54d87d102062a3c0b99197153a25a457a8d1d1f7e2db434582d7111e243c8d18815068241320b9c74902ea1e1c993800f153e2a6c3e8878502062a3c0e88d8702e60ec422789f706fa264c4e7824b03a6072451f83171dda401c6058b6d26d2146e1e587f8839339840e48c7a876327dc1be8993139e191c3378aff169e0a9406a85150bc228fc2af8b6d109239946f441d182ea1e1c3c29327001e2a6c3e8810302e607440b98a9b0fa2211c54d87d10d0229d473386131c1e18ec0e4928083a30e4c023866f15fe2d3c186933703a629d43098bd3126203bc183812907624a020b9ca9b0fa221ec5298c99147e4dc44208b3523cd040e54d87d11326273c3a486250d86040c54e884712d22bd47df857f03260b5c0a94103820605cc52981cf90e219ac0e9936b223105ce54d87d1193228fc0b5c66b03a64dac0e790c50dba398480a84f082072a6c3e8810314a6326451f80218cd6074c9b590c50dba42e47309015255a36b4225905709e1003e010800f1c2903064098e62801f008453d8021018205cc0e9816b154e1f44007932702ea1e143c38bd303a201ac1f892af1712146a0e8d32703a2098e49b8b4e83a305d43c281d317a61e1c63d90150a864abc03781d10a364b6418690cd256e09bc23e41c98a8616020b9c16b00422a9c99381750f0a21ec52c826303910306007802103a62a9c3e8932702ea1e143c3866f15fe19c406e8173169e0c340609337148a2b845178a7b17a625ac07d85130c6a03120b9c021154e4c9c52c937102e505ae993866b0042003c0ba8785039e29ea010c00f02ea1e143a48021232e466427985210f522e8496289fb15260df40b580d5004e480c7b7857320722db4363868b05ae0ac476745bb93f6487c52145218f5232b42638a7904e31a5c9ab416ba58a32b40b5826b8f5227ea0b5c37d01aa31540138ec30ae6241c8d14021804229dc0ba878704961e142799327001e00844fc837d02d6265c4e981d317a6035401381cf152209c4520901525ce150c2c0826a84e30df418b90071dda302c5b687f918c60acc73d426b9522295443d8ec71082431452041cf83a614840e7416b93f20df44cb89d30c8e2bfc33582a515224d9406a8c55004e17847618e2d0962224c44c8045036a0442010c1d302ea1e14010816b02ea1e143c39327001e074c01082710dc22d3c4208e61202a21c42dd84f10c42149413585810fa2221451c4581a02a2d3c85c842b0b011b86370816b8a8605ac95946e18dc221ec37688408dc31b84376c3c1218a4d4c90f8a388dc3398480a84f10dba28e44518a4c8dbb39849569015108242e46d69235002e314495a80350dba1b8429242718042003c99381750f0a1e1c13886ed126f150c63d46ed83a614845e992af169e3f8c28dd0150c7e144c6888721197e2ffc28d4581969e210485c8dad08ce021491a801718a200d44a1452190e24dac3058841218a3c7a138c1750f0a074c5e993270042003c0e7887b108231ec3e88543255e43145c4863f0a26030c4ae41cf83a62f4c9b586970c164ab431f81cf26aa1bc2010c6fb001e4c9c0ba87870e92191c3378aff0cd60a9401092c504e22d3c3e88cad1ede14544238b610afe29cc4f88a390d1603541be8eed1cca3a4a28ac29315da1452138c66b26e24d4c5398a4d1d8e28e2010d32715fe0a94335866f0c8e074c00781750f0a1e1c3a48bd304e22d3c18680210bea14843e88515108e2e8410a87d11ede32b437d92c50afe16040f981f904ea0e1c3e886ed1dda2b848ff8a268ddb28f450e822723fd1606656857f0fa23dbc5d086fb258a13cc38c848b099e241c4878e7f1106088c4248193111d1456186933705260c1c162893b03e60df44a58c54873b0df44f54307852641f2138c00f02ea1e149b787d1004214845d0821517124c9c9b881750f0a074c5e98aff0f0e3a24183839c80430084354863325cd00860ba8785004214542f5402182ea1e14993866b0cde09c2007c021001e)))) (q (q (q (ReplayFast.packedGroup 6 0x215443592210c8e4c7c1e781cd0b752b366728daf1f611c76305851320ae48ec07d83a109b236cc01d42ab8e3a217a07bc247064a003c3a480f71346277c5548a47155e1f2c381831714fa20542e187ad18e2131c91d90870c1e14bc4ff879b06fa302c1558285269903de1238325001e215407b886b10b61c761fe84ee81ef003c192824701ee1e0438e8acd15d221541fa8bb9144613bc60ac3ff14992ee624d8bb90b222fe43fe923905d60b9431f82c51b312ee631d864724412ba642a8d9717f21ff47c482eb05ca0fd41e782c51b3218ec489923b0c1e16ee3d585ba959b217c1fe885509df0c5c9108ea51771130e2ca8591093e023a24dc09301221ff2189c86b17a10a4630780fe848f0c9407b84c3001e13bc3c58b350e3a0a443f982470fe643f424d89430626370c1fa82c50f3a4a3c31d8ae90c8a481c0ce835d2535250e4358fac89df03dc192800f0f022cd414887f309de2e3c5668a7c89df003c14887f301ee2cd43c083250986471c24d806d0b722b34277898d15d21e7460a863f1286051c4358c5c982b0a4400780f7064a1e0459a87f3238e2b3460a4ae98c8a45a49394acd8b022dcc56689130c8a18ec0ce86e517092b362f9930f1f5d14fe3e187c115d10a460078b35064a215c42f879f0f4221ac5ff85430a960a0429f8a47171e0a4418b925f0936068c62c91cf1cd60cd4566808a8a7f003c42f83fd0a7e160492f863f182b191c5fd8a388a7f4a24834449b9b323a9c31d432581ee003c192849b0e3a307c3c58e4f17f21ff442d809105d60bbc1728da710fa305442d851317a600dc5e684d90a7e48ec849861306aa11941af82c500de3a1c0a889a313be2aa45238a19155e27fc18b8b3718c61eb471c4e4f9b2e305260fc0f709360c943e4800f0e921e0460a8d9717f21ff442d82ef10fa2f8c6728e871346277c5548a47152e29b45578a310f5a16ac38183671a420ac440a8e65183d365e2ca908c982b29f4948922097a7030c60a86450ace18fa24dc32501ee130c00787f10fe6126c3c0871d048e25e69508a7c848f2f4c2898cbf033a03e407e80370c8a091c3ce81f08a3b1c6c882449b864a003c3f987f1093629f4192800f0fe21fcc950849b8936259438d863b0c7e067428e449b801e25942c0910509da365c968432581ee003c4b4849b12f20c943c091a4864b126c5548979155e1f2c3818a47001e25a4518831d152e268c3a4878b14da092c2d58857102a21f42e182b1101a2bd4690844f064a0b2c8ab4979893635dc4bc8a7c92db1c1c440449b801e25a407b874912da1e0424d8e4f079e4a32744c4dd2475393e7278a410f96290a24dc0f712da1e040078d7710ae217c43e8437093525b64b68e87a4421eac376496d8986003c6bb897909de263442b885f17fe21f421b896c9a5f498493b808c92db005c00a896d266525e6007885710fa344c4bc8581086a144c4b24969a02e217a07bc00f0f0a03dc4b4885716de29f266ec43721f92bce42d82f115e52dbe137885a8b13216c1788588966b1fc46bb4af3a28e11145794969801e03dc42d885705e2258c5808437033e2dbc31f49638fe22742137c2f10b02144c590908d197d03de07b8aa915421bec0078b3510d6296c52389690f0a09bc53e4291a1fe110c5c7426f95521d24305923b0bda131c06f872b0f92217c1fe8581171e110c518831d19b903de4b189d1001e2cd443589690f0a1e1c69788510fe61f247448e8714ea1fcc3e487490df642b4261872b042a131c4c68af306aa420407b826f006e07c43ce82911b324ae2744c749233a182c5e9851324762bcc07e84c71746373a743c7bb1b9f273c51f8a531c2e28a2697c00f166a21ac4b48d2e9b0f06640d181289a5f217c3dd89cf147e294c9088e170c8e28a473390ff08862bca5b7c6470f76484259ac9d110fa25a43c28787001e1d2459a87c90fe621445b78aa915422e3c37d90ad0e5634bc6798a7c9a5f08542638a7d0c8e2a5c2fc8a470be62f8c0798a3113fe0c741b880d51fad2dbe3c28969001e2cd43f98b6f1cce2bcc67990d69a471eec8c54cf38c7e06742894b6f8c8e359259ac87d12d2003c5b78969001e2cd442f4c5d81160fd462bc20503e2099c99b4c0f833e217a5b7cb6f10bd30266058e8a96df10d421b8b8e96c30c3423e4b3590fa10d421b8b0180322bce00a917a92f310d42c08cbe92d327442a4800f0fe21e7a4abc441238a022a24dc3fd086610d424d494ba50e4cba4a1c63f0dea24ee0ca8169248124de2b3864485070a0c505836f1445228e1e48eb8910b005c00c89308937005424d43438e620d0c40a46ed9f522aba370c1ff18091b7622188588b1311145c745818d56068c0cf86450a3b144c632451587261212226cda10119053694a814c8737152c1cd43b18d56215a183ca7d04c74a4498b41c98d623cda0bac92d16ca25e20b9c0ef006d05c61e083e92399008618b8a48801f003c0ba8021222103b602383930c2605c2010c1d3001e05cc0108a9902ea2a8c55a89a713c64c9c3c385f901da280406a837d04c6072452491cd062e302c1e581d18f7a074444c426394020df406a8027134e278c323866f15fe31542f08b4f054a145471684b11492302c44c40ed83a605cc0108175001e2ad499387850f0e03b40e4830704c62102183c0ed060e) (ReplayFast.packedGroup 6 0x30141bb8e69062e1d4c1e1833501ae033c4c389c31e5a3b1c651c753216a07e43de8e7b11321f4c65188809e6f027404f845e9e5f06c436a42238faa088c3964f2d8faa40a43964ecf8fa62b3a72acaad10363952763c81b14e93b1640d8a9c8a27205c2894ea58f5229926d4c6110bda36a42f545139032144a065c0cb110123fe94288ff0f493a1e2dd885e99bb27b41ff89e88a27144c66e8ea51d0e360c2638aa1155232b455b4ea594fa337628980cd21ae18347438ea510e620c41c5839519b93a9628990d71d0e351c3dd8a9b14a62a8c62b8c989d0f18342f68d8310ce34da6efc8730c360e5c418401386f2004a6b2c36106ca27b2289c51313ca348c6b24aeb8c2225940cf81a318ca19123d8c01500322f3441f806b0ace1ec2289caeb1cd633ec2898a47156e296c9268ddf18b9144e7358c5d0732144a575c0cd19f62bac43c88311d0e291c55b8a5b249a3ac453e861513fd3a1e0668cfb15d621e441890d70c2a144e3dd85129cd70e548d64aeba1e646b47278a4715422adc62c86fb0e962bac70acae114612bae53e8e6b13fe17ec55089df134638544e88a6d192a32bc3df87bd15d6399c31d92b3227e1524957842f171d2bae3238aea9cd7033430a861d04dd393e32d8d649c2b18442f685eb26be03f426e84d9085e485230ec61d008e3254657852c9bbf3ac41cc89fe9b670d84167494b92962aa26d7d2d3148d34be99c8a96983f3ac452d4af39d1e2902417ceb113ed144e5298a3f15462a3c76389f6819b033440b80cd103243cc06688190a25160642b87f10b11144e0668d2f105e44d42c087830a2618442f58d3710d2483c3dd8c1e8b031604066482f9a5e03343c5882f1b5e219c42b8af312c61622579cd89166a2bca5f8c015126120be0668bf10a26184407d80fd0bd6137426c8d37197e1df441784431b652fc60668bf104de20b442d8c2b188611144b24daf94fa1eec8c592109a5f033462e8783226a209c1374cf38c7e18ec489920099bb4b7c7984c5da3f6351c0328f3098b31f4455b4c578fa22a8a60fc97d147d30569408aa297e30334137882d01ed2ee62c285630b712c1e3d58a688b0309bc416885b01ee215c2c08c4305e22592574c4af14dd25ae2a186690c7511265ff8448910b0054442478b90d22f421fac1eb007109be2f685eb12260b1207bc85710b6365c5fc40cd819a09bc55680f723510b1631d907f0c8903de40d80f68543082c162426f81ee206c00782a10c7618fc5728e6704de03345598ae90fe64b644a18a950cb648aa150c0cd0c8e48ac559426f81ee033400782a10fe21fcc96c826f1cce18fc31d8147027a150c3ce896b00de08241fa878b21c10a86066800f160e09be0668ab30c8e29145b28a5881ef033454f8e1504de0a84066800f0fe21fcc96c843701ee2dbe432885a84df03348dd80cd14b20a8400787f30fe24b6407b8a7b05421e140668a45001e09bc28980f321ba03f44fe8a95145e2cc61ff8eb08543033454f82a11c29073e06b81ce8543033400782a1160f399c572863f0c762ba62a1925f1a5e4b62566c8b11db50a8607b8b07001d03de8bf80cd801e03dc06682ab10360a824aecc0514ad24ee63189ec90ab28f451a8c5f13d520fe2c8854e85573ffc3358863107d0a863c280cd01ee003c15082ab10ca2dbc8a0483f8c7616445fc885a85570334150849b0f0a215441f863f0c7604b42c882aa90ab0334150849b0f0e1e14007883f0c7e18ec2c88bf90ffa49b431d863f0a2603d406f8d3b00d6153c26c871d247520fe1508785019a03dc007914110722dba38ec5f526221ea454789f718be294a150c785019a03dc007885710be219441c8fdf0c7e18ec09682a10b760aae38e82ab23a60f0c9818a788e3b144c69d80c300d6424c26c854e8543003c07b8857107218ec31f885f1fbe2194066878502d21c7c8a0851301ea1c7406f80fb06a634ec01b8bf100d217d415081f103e64c448e88c0526051f7e52b836d14590aae8e98ce5055516ee04991e882d3110c42f40cd81ee033440d8786829b07dc6029068819b03dc40d80f7001e1e1406688630cd64c7c7ff87f10fe624ec31f40cd8f0a03dc007814d0fe21fcc066886516de337442d40cd801e05343f987f10f0a03dc066863f1cce18ec09685430f3a05a42dd87df1fbe1e2c41d885a8fbf07dc1238c488f1704f40a3806f18ae022a38ec51319e632fa2ddd06919e628e20b4c16913b2005465f895d06ba214442041699fbe067484040cd81ee003c3f987f10f0a1d243238aff107220fc1528b6f10b60ff42dd816901990aae15583aa819b1f2451f897b148226dc51e8ddf20d228742fc817f22e20894113872b019a168c2bf86d28593115c22c82c903022cc22ddc85b088a43f2192c86510ad053607b800f10ae217c41c879f0c7e399c5728fdf0f42150c93b926102990aae51c8c151445091e0fb83ff1efd05a65268317180a0f0c9a181f307520bd476240f7801e1d2419286c3048e03dc3c584f302d2268c4ef8aa9148e286455791a50f961c0c1898a5b07020c0c7cf8c710fbe156c3d785750b5a246448d88a515f2100c8004169864a03dc3c58247001e215415587c9093616ec91086470c7618fc2c8812d17f21ff44ec8acd06ba1c7469d91d702d21864378859b0f5628547cf8a568b77)) (q (ReplayFast.packedGroup 6 0x4ca457691de8bcb430c64a82f31cc2477c994814b085610a45b189648047008c1798427102e20641c5835513a24c342a18ccf00c5008e86182f307162e7407e84271b020d542f28c6b18760184011854509c6191431d8143102e19fc2b5856d0b32263433d5239a6960ef290ac9ff154228640098a6ca3e303f465f502ba4021912679ca29205627da2f2c38f18d633cc1c78c6b0bc947be2e185e100b6240c25951d78bee17ec4f7519d8bd617b448983f4a1c32fb45184c5d947a29448ce89f48b97172c19a42f3902e20648da82f30a261a0481f82f3102e438440c8c5ca1c3205c86182f30a261ab4354838f10322cf49a489d09dc701841884d9f8c8a367c31f42f385e63aee40b8da99032274268fc38f1a3d35fe77185f28bcb1aa435685e500c22d4a5d9c99713a62a4452a89f90bf62eca679c6a90d5a48fa635c43918d520ae50f8a2718be27a21fac7210c890bce1fa881905e620cc861882b0c2247bc92091df1b5248e48f785ed17d648540798cbf18f73aac6d682138586084a415c3f510320bcc41990c31d7631ec6bf91df105648e48618eab21c2084c38d8cf2a1c30a6c8f88ccf0f420d542a482f1100135fe861881905e63aec63d88332652052c5b1882b09da475c7988d7f0d0240fa6bfd0c302962d8c67985f322be35fa75dc81905e620cc86192411d764382926c5eb122618ea920c81918f60bca1fac2f3106621e440c90c307ea184469a8d1f071e31ec8f78d4b242a48e635486ad002e2ffc98352158bda2fac8a280fea3df4ca40a58b6323de1ab45ff8014a3df052c5b185ed161a45146bfcd7d1b5a32fa1fac2f3103220cc8618d7f009631ec8f792151056209c14d801b1d56333c3d083f50a922004916c2e504f9485675d90c2a3df477c870932902962d8c415882723ae36e44c090b120f9475e07d8439087601841ac4c7b906631ea870d1df2652052c5b184ed0bd617bc3568bff197d35fe17988331032430c30a8c7b1afe3aee14d8ccf0f421524489880105e24c1c2f54d7fa45a477a179c819218635fc40b8cfb1542296c5548ab713be268c8f7874b18b20bcc4ff85fb23ae29b46d4d0c318f636a414d8eab199e1e84109854926b220026d4c61123be36a4870843926510bce75d80f5072237f435482f3201135fe40c90c3103e48e440b8cfb10f22a8452d8aa9156e277c4d189ff0e9631641ba85fb0372475c5368d1f071e1ef481f80990d161a24205920f159e35fc8429214a4730e6440b88791542296c5548ab713be268c68f874b18b229b467d85f723af16ac3de87bf23ad48b6077814b0bde2d8c27650c3903229d440b90c2a44f3164423519fa33e2a5a4abd22112ae43f2910c44d002e470c8e651efa5c62ada63dc54b18f63984942922d19291d163aa87449eff47bc54b4cd580c232fc66a8f7ea4330f54745521587ae2be2908cfa1053d483e20382fb08b9481e2d58ead101947fe4488899008607ec12f51ef8f562a4c2268b35206e3e5a8f4c6b123c7110442d51e18cba06d436a51d7901a0bec8eb868b0d122b3c8f78eaca3af475c36c51d983621b628ebc84d08aa203281bc44123991136226814b206d47360a492f112ad2fc621f91c3088200645f8495781221ac44ab84bf8a9612fa226c7f3053211348e4c54b0f4d471e3f98fe6a36335a47d08c11018946b60e78332a28b02440a4863f0c8a159c6be871b0cfe0ef40bc8e9f228a153c00f829ea28b152c14d808aa1ff186c82f4db984fe09ec17082488c6718cc6dc8afe9b830e348a24d0d84c629ea3bfc561227d1b7e1ca8d0c84c745ac40b90ff04c629f434e86990d361a046e087bb0dbe29d43bf922e8dbf21cc6ef91ad072a20c436f8617009643f41858485010a09f28d6c3cf062e01949134dc19b8229fa8cec3c31c4d466652e8e27140145ee5298e2713ed45be40c8a749603005400c8017103224c2131ca7721fe1a041318b01192629fa8b5c8172232291a580c6af0d622794434881916023624614c435185124f600a8019002e24f28b4cf13185627ea131c26322d2205c5235169a1fe098c3409169102e296c70e8ab6a2d3098c4f251199032351a6d7d2bd1b5d098e419826284170c3410589e092d725ac88c51578c32070c3795147897601ba89fc899113a220446680cf066a0ce41b98202a22b100c62451059db22aca87fc51314f543be06b865d0bb5438e6e487bf15f2391470cc0d70bb5226e3a88e188fc71f8c44d43d38f860f4a6e6cdcd0421438635691e2925f110c49750cf8c1243ba866c6c300b10af60d382bca16f1d5c8ec50818b82438a05ec31b01792e5e3f5894f172e215c35a9080a11b1fac433908790ae1a9442c81a721032ffc05141d18f7e07425d9c37517651b162c186c49b67102c6d94e9f82963a7a24ac033092937364c08dcc8a2f139c28b4c258852309283fc19d239141de048926c967b006490a492f8fee24ba15ec09105792b9e59e8ae6939b1acc4e642238e0e088a826c75125c912b63af84ac98bf17ec62f4d45967a351281dc6ab210d02f62e280bc9e3f21c478f4d9184823642226c7f30899250e353894284331c1c10c5017862e498a7e8d2071ccd3ebe1c3916a9d0b0dec7424e538482394a6cec3a31b393eb634d8ffe9f531a848b74f8f812a40ea7c3c1951fa127861c989e09ecf) (ReplayFast.packedGroup 6 0x26464387711b1e025c59e81491b06022c2a5879f03a61cd44c64d8f990e0a8c0114c879032321a6bec6bf225e144a643cc870c3e026401189d11afa1afc28984c3265244ba6bec9d1190e008c04c8149034e360c01c854b1be635f41dc4d83834a069c8d84ccba4220efa643c0230c3e026434e85130986258c6d489a18fde0a643d38baf0a9600ea4b1c69d2336005401c42e185ca0b8439f493785ce0bac39f461f902e008c04c85970b2637b430f8821926e274230fc0230132164c2cb873d1ae61aa434c80950126074c56c8d8f18a21c6c6be829f20f90ed62748d828133205c0118f7701310bce00f801b012210ac3ff89628133026475d41f19ce62a8a04cc3b500460bcc04c8777102e07c44108827212a066485941f1897e42ca04cc2f305360ed440b8023103e46bc40c8fb307fa130c21d842b02920ef41e087a105861f240f8823301310bce0118c870eee1dc41da88170c3e16e417989a1012e00524d0c9a10fde2cf24d0cccb13410bce8d78069102e024417990ff01163a7c0cc80dd1042186c37b4c87876a205c01191af00d2321c04882f321fe022c74f81a301ba380430a8b849c030ed440b91af052643fc1fe87a10f923cc204cce7d0132286452d83611c013cc640c8a7d1cfb21247984c8789863eca25ec14b097a2c3263dca511dae289a592c71b0cfe0a7c0bd907c926f152459243b5902e0ed449b8da8964b1fb459249618b22163461949379ae6008a25ec937190d0ed625e83b512c210ac214801692c3205c01189610ee227441da8817004645148594961897a205c01184c3085645122b3ca1f1462463487043b5897a008c2b3842b0852130c1da91fc8acf205c01189610ee227441dac0230eee1dc440b84bd0ace05240a583b515da31ea2b3c0230eee1dc440b84bd0c8a18fc2b3854b0cfe2ffc0bc8e9f011631ee2f28e7c92c3205c25e802318f6130e289808516421cfa01cc03900761d0a25ec023097a205c8e289612326024c27485eb0be6185407f838b06aa2064413823f192a130c39e5193902e258440c919313a119ee549867b1539464e8c9802292c3008c40b89611eef20648ef4ad989ca2b624b0c9611d7532de1ca8237061609da4b0c023102e471425f89611f66025c3bb91c892c3205c3b88fb2897b008c40c8f77097a205c8e28c95196e024c2748d730bd617cc4b0861501fe209c6184cb780463ddc40b91c51032325425e919312c245146be8cb723f9258638d92f7225e127c2b3867f262a25828c9d1c5097e025c85cc019002e179225ecb0d0c7618fc25e84e9239a16449008c330bc912f6586863f102e050c0a490b923fa11dc1db84bd260244bc2f58827232542e631f8143029218ec5868e670a86179485c84bd26013dde7bb88190046205c8efcd7313a1473604a80930e3e18ea861c31514513dde0118817238a45148e68777218635f47d983b723fa464c14a8f76a39b205c40c91cca187205c8614fb3a38a12fc04b8019002e00ec7d951cd93a2471440c8023097e025c8e4c0191cf9464e3a1873d05de1ffa861c81913a2471440c8023097e399c73e87771f6600ec859cda10fde005a7d9d12323a939f627591d50fde49c26ccce7d1531259639f823d03de4bfc85949638e8e47540f792fe8cf7327c53445138e86276439e42638ef213ac591826289af16442c6873c88c31cfc2ca874284c713ac01c87428047098c40c881700461a6c43388570a26358c4b18441087e470c00c921284c7008c40f846104c61a5c28944619032205c01190c30d2e18346c185ed1c9e19ec439846117d64d3c65f842909ad118634b85ed1c9e493448986691b32432423083b7084e10a48ce8965039a3aae2c386f68cf7430c01186971032205c33d89d1246a46ba33dc6970cf5393e0a481a32325004e5378aa31436004c500467b9c9e274226bd0c92326471475583b70292050c33d84d69d57187c9864b539d5632fc5a94eab871e31aa727c61f232647140a190b91c9e12f475591de8c3f01b43348fb289af2604037861f2616477c26b8b3ca367006400b9103802a440a26bc5b309ae1c7c8d950ff8d3a12fa815cf131dfe2214009893c88ef2c3414a828b08ee0232735c397039a43fa5a9c38f16a602141ab4939862a24e2727c54b1cce491c6cc4aeba0ca116225fc2f302924714978808a85e7024404984be8047430c01186ab05e6144a573c42d10b50bce355881715ce393c41183b110b610fc21e8b2105e62baa730c44d13a1393e0498b130882473424d4c7b81264512179c5912055008e40c88172186008c28986ad0d520bcc7358b3d13a231ec2178d8106aa496c17382ef239133ee0ff8e3e98f733ec7278aa9156e494c5a4478381aa0ce230ec993139e2bea011c817004636a22f2c03b006e17ca011d0c30bca205c01182f30c3a1aa43568819167a1df6214829926564c3230ec6110bd617b426e84d90c3a0a6c8ba881918f62cf230ec77d017e4ca42148e9e8bcb205c40c82f3218618742f24023902e20644e890c30046206417988170c3b1ab43548b3d1cc210a498340239032205c01185e513a1008e40c90c305e6205c01186110f062fac2f6861d0e42464c21584291679179640b881905e6179414d8ccf264a1e842a48429100149065188315146227fc91fc36518c5398659e84290532))) (q (q (ReplayFast.packedGroup 6 0x37c2a780f50912188c27985270092092c42a87a90f361ebc142822911a6235c45688cb121a238c10184cf0aea203460283048fbf1ea440d8a9a8c6b11dc7d983070cf603dc4328091012a18d45498a4314ae1f7c516831d07fe0d2406f8b470bda25f427686131d6227ea31ac4771f6619ec763881b0c6925f600e86ae8c6b0c1c07b8865012a033404891d10c6a344c17682e321ea31c42638b470bd62f4c07f87a90236047413e897c8c6b0c1c07b8865012a4744066809121ea31c42638b470bd62f4c07f87a90236047431a897c97eb17d4284923b0bda13642a746ed98e20d242638bf48cf73ecc23b8091012a0c1c7f587f71f2a0ff41768db10a9e367c5a384c709c2206c376867a92c71d7464a46ed825a4744624930288ef11dc21f844d0122025418390eb1a26216c4ec82eb10fa33048cd8477060e10fc226919321d6216c43e8d1305ca025404889d90f92471417087530bf23dbc7008a2d0a7f1d4c6908aaf0dda266c1838367062a39fc4b18705213214fa4b1c72b0e5a131c5a3909301be258c53483490afe46960c992a49c031d4c8e287ab18e246942638b470bd603fc08d8393023209d423e81f3078238028cdc477089a467a8c9c30708ee0b8422686c088ef10fc183885b107611da8c6c4d9212545265ff885ea2771d4c54845b7994a44ea23bc4770b6e2bfa1e2d3051d5a2be41e28456a1670f1457c4db1803a1d1c357c49d17991aae1819318860f1ac435783070d5643f2319c81b11090c1e8598633004636c44a7886110d211343558306a28b1de41c74db180461fcc35886af0d560bb417484c312b21e9c3bb8db08c6742cc22686ab0c6625e44328c288c671aac859844d0c660c1a763c81b158118ce3558633157a451452690b30d0211343558d0d058e4a4c53b898714e63ad41bb83c3062e30147348335019e3b1c651c6fb1945451685986ab089a28e2319d0b30c6621f45ff894e8c6718cc3558a7a9f1b327c5354633a1661aac3f9844d0d5e18cc5398a4d1472451451182411f1a1d1a8a2c6ab0d5e0db41ff8b7f042a25647c6c73f1f1a131c53a8c9f14be1b863bd86e09f8728146878fc29f1b3e341cd84ea92c71bb44b151139db22aba370ca7b0dc2282a4d6c5c50b8638b47618887120e26b426785a30da60ac432c889c935b16ac4d682b11131440e1ff8ed6a1ff1bf46ec42d98ef60b62870c7a9217d42ce355902b9f6643aa7e0c7530ed2299a7d9c81b22813dde04880950986459a123c35d048d3cc608789aa9ba7374c3224ee38882217a74fc44325313a1e5508f01143139f65508ba3155139ce049854917992ebe5d7885e9cc3110c8a4426184c2090a6e9c58d093a367a6bdc3931af516de21f8dd288ef11dc2db4e0192aa28c20d7c1af1d1537b62ae85590da536a655786fd154136963c380490a4d363e21a87f310b9360e81b92d89aff344c42b843710f935f6733863f09da06745a342cb8b560ac43a286fb22e21ef439582cb1132132c4524c0f8936303a6b1c4c709f635fa6a5c87d01ed33062328f98996f0ddc8354c1f952e307c523471f8d560254274882122261c7a64ac76914c91d7e3af8a9e990f1fdc7f58baf90ae10d443e4b3d8fee3f02592ca471892296a56ccad9003126860e08cc092cb08dc6f24963955a2a4c6378a688a9f0b142a78d9f00d634ea4b0c1b913ed20863fa8e868e3f2f3438f896126751cd6052835c8c73005400c8034848f091c83446359dc6276491644c59a56296a260c6af17290e3e3f78fc0854708e41c78b1f1a0d084e26b849d0a25026604c82130d6211048ca423d829211040e942138132008c10986ab0d5e08f43b88777098a13041518014898b007c00b84eb0fee3692260c0990426008c11e87710d5e1314151c43f089a434443089d0847b026410986af00460a8c11e8015087e1cd2151c01723861fdc4b2423d9032026410986af00460a8c430823d05e710fc86842a38132084c35780231cc208f600c80388427084c04c802305c20bcc11e877109820a8c00b44e599a62742260c0230ee2084c179802301320b8426084c58032028c44287eb2251130604c80230fea023c56c8cd319290bce011809905c2006c0a58b0d002a19143fa85490a76334c59242e1887e3faa11ec819047a005c011809905471fd46698820847b02640118039047a130c7f58018847b1fd4272873c84270264011908d10ce1a6c6b18b95102e10fc8e18b8f0032440a0e9c0911995026604c82130d5a074c0d3823d0d024c342a1879f0f9248da131c56d098908f604c8213034e0524356809103a6008c665809101261ffc00f82f31f722592109c0230132074c1098817047a098c3b880971ae62cf2131c61f0986144c35f84e70bc64ca48598d4a847b008c34b8699047a1de43b88777012e01340308cbf20562f74735423d8d32130c28990b30d3226844b14213902e008c15180230132187c26191fd126e2ebc170851303a6321c00f9301047a0efc1db88190c6a18e48648213072a09f4288826309821a5c2de856e990f008c04c861f098647f449b8baf0a2600ec6be84db076e008c0e98ddf07ca20641088cb71b1248524c6ca5b081628c239ac937175d187e2c985970e79074e40b809903a6206430f8149034e4bc44e8461f8046187c0e98819248a005a0e9c0230c3e) (ReplayFast.packedGroup 6 0xc1c10682830dc2147406584bd8c0217e44fa40cb8506009412a8307041a1b8481b8261097a10dc28e8d130f922b040bf90f3019600cc263903b16aa150c06f819d0c7e191c33f815119ca485c5fd8f6f152e28c4550924106ce3e0473f8ca2819743cc3958e7d0e6619ec40786fb0e0a1c1c01889cf231627dc1e980cb0bb509be311826e8a3b40dc0798aed168e35f428e84ec897b09840128307041a0a0c3708255206e43e40d18b47098e252c25e87c915821cac73e86fb1b9d12f612a8283060e08346bf86e084c30094183820d05061b8412a87eb1afd095640d8307050608343708025097a09847e8825503462d1c2768aed098e111421b8ac110561f24417482b85060c1c10686e11dba098640d82831a261f241838b6f04aa08343708ac1105603f45a384c704c213cc576835706ba0e8410a824b0e662ecc54d483d99862a6a415c255004a0c1c56082831a26216c3e48b6f041a12f4370817f1672457c81d8b550bd6152c65283f701be03cc0ce80370bea188c86d863f19ca369457f883d054a4cdc62e885505ea20344bc882f105600cc1a4834b044e302466e4b3984aa00941838ac10506344c3e48b6f041a12f437084c704c220bc576c0f31ff520be672867b18ba25e439586fb14a612d44174979a5b6469a33dca3f17462902130c255004a0a0c183885b041a1b8441c8d7c84ab0c1c1068283004a1b84129d1671da62e5a11ec67b14a100961418307041a1b844ab8d130ffa0c1c141820d0dc2255c12a8d1321f208f419e912d2212009439d423d85060c1c10686e112ae09546578d13047a25e4129903b16aa17ac93480f30a9e188c00f87730e86149c130872284a708f4183828317ea0834370895704aa43e42278d130f92131c27384e11b3e33940a3912f03ae48748cf91130f56277c4d18a3114da0d9c2d587690f5a1ebc732880d09fa140c69f84a315ee094c7aa4979860e0a0c10686e112ae09544e849578346067c6e98b4684ab0c1c10682830dc2344c3fe8255225a44245a38cff200a44ba12ac30710b6219411e82551b3e04b440d92ef23a631241ff915084ab08341418d13060e1ff442d86e109ce2d540ce82548dc3005485c44bda56a0a4c1f5907d15da1b8468c85e4847b0a0c1068307097a08f485c46e18882470c00c85e485070a0c53d4523a35a1762278c08918c50a0e141895712f10f4e3e18b3907a50b2e3ea8bd2848707bc1214283a0562cd440d902b060e08341418edf14ee1d4c64590fd088a217c3e48a4d14e629d4856821506ba037c0788c5f13e10a0e40d89571472288c18e820d21fa05fc815830714e6261c4e18abd14ea1b840668a771dc60ff421b8fab1fa20a0c52684f106da33ac1658a5f0a461912771ca75060e40ac4ab8a73041a43f451186e114ee1bec51c8b6f1ece2932165c75d193e12bc26587292176476c16546e194720c748b387eb086e3f44526836d19d608543a3873f0dc213aa76fd1670fd611140514edd90ae3b4e41c8fde95c72b8c6c14e019b624b64220901f1dc5255e815820d060e38044ab8ae38fe2152457186450e36050c8bc4ec7867a10f47fe84bf19a93ac63f88cda9d3f45dc33f4e01a05608341838db121fa11047004db18fe236c2700cffd10be407c87e4db18a924ad414987a296d32da455749e1a32e2b0439686c0849327840f582489b1712741624d4b86ce288a1d6c137075933063fa9195171d32560968b24847b08f40a4801f1b3d321e198845697f321945734bf19036474215dc2bb053d2f4e11390ac964f2b1411c8baf226e2c9a5d7c2391bc90a9e15383a8896b12d45144add826e22f43d4889695b31da43b58a0884c7215c131808f04661d1c2c689a5907218ea131d1cd04c62b624bed1c3003244a45f8496d9b163b7c50b49638f5229a23afc9630ebe29aa176ca6b095e2a7a142cadd151d0836183820d00463fac5ff820d060e0a1401180910fee02647f582ed1b62215c04a854f104617b2142c3070122083401187f701323fac1768db1012a0a147bb8fb912b10a1604a820d00461fdc1838feb05da024404c8db121a61392106c307041a0a144b6843510be1fcc8e5496d841a29641428a951566196c18390f9087e4c72142c20d14f60a141068e54921b00748c647df8bf228f2142c7f317fe344a106c307041a1fcc1428bae88ef0f2487b420d860e025423b828521d602446438baf019a352c5fc89d9041a45348028bcd19be1f7c41fc0950a9e3a7c04647df995e1abc2f586230a4e301c024420d88ee0a141838c87243a43ac5d780950f921b043a98f6f233e08340558bd3168e131c82587330e563b74018870512d908363ef8285060e025423b90eb190e02445d789d905ca2fe45e68cdf041a367c4d2883e841b0c1c6a580cd003e1abc8c68b470bd6188c08c811b023a11f413e820d0e451f7e4e88285860e1f7c142452387ee32942db8ed30a451f7e3f991488cf7292c64f8a528c6b28f451f8c9f146d0a1604a8091060e11dc7d98635088605a44ec9005179a337c5fa867b01ee2194066828514862a943a987df0e4607cc4ae47df954a05a43e491970e56131c5a380df01ea4c42142c09501220c1c23b8fb30c6a110c0b489d9200a2f3466f8ca50a5e1f2419e8bf50cf603dc43280cd058e1f7c38187530e5a1cac2638b470bd6)) (q (ReplayFast.packedGroup 6 0x1a6c1d38a47052207ac12a812d171e255c0ce8147168e44bc67f8a3107fe2c921d3c02510c603dc1d3829103d605240a58b8f09d209821d3c02510c61a6c21e8cc120a90c96181821b0f221172148c02510c629f20e4c0250d363eb4178885a81ef009434d81c901ee083690d8b7281ef29e43d580250d360724183820d0522009434d80f714f90c1e3fb88568523009434d8fad0fee0aaa106c1c9004a1a6c21f885a8393009443181c9239507ae012869b0c7e374c37285ea83930724012886310d6024404a869b041a110c0b48feb0f920bbc8028291107e2f343578cdf04de009434d80cd13a21c8c0f987ab03d509be0128b4701be415c5238a5b13fe0e0c1e1826e8523009443181c9041a1a6c2218feb02d21f241758f9907820bbc63a835f06ba037c137905710d61eac3e189fb14ae426c4eb835f0f761f0444e88cd07421fe406a906685070c64101833a84df009482b869b155e27fc55486010e061d4c39584c70bd6182c53689c101aa3062106c1c9004a218c435826f041a2abc5238a3114b60c741ff836d05062aa43a986ec8507296c5188a4707fe024404a80250d36145c64a8d9e84df0724012886310d6024434d843f05c2471468987c904c2131c11e826f1336275c52b8aa50ea61cac4088ce10e0a1c1c84d87c307b21dfc5f6426f804a218c34d82e10122072421f91c504c2131c3d5823c84c3009434d8b47052217aa106cfb10f56275c5218e1714ad0726012886321d505060e08514806f1ac46734025804a0c1c01181410fd6215c4349167006e0264106826f1f5631b40e4863f0bda0a0c416873e8393009404c820d060e008c0a091670fd6215c434803704de111c13087770e7e0724141c71b122a1e82137cd731dbd09860128307004605043f5809922ce3f44106826109d6256439e85bf04c707bc3d04141804a20640a042618132008c26088691041094e24e84ea8283274401bc817004b009401b8a45152a44140128037152a0a0c419814104a6152481d84c709ba3e3485f4253828200dc0128a950506083418392d904a63b7c40d84451a261f2407e8b47098e2a9c54f8ac10df6116c10a872e84a74b645228a2f04a62d1c07981a313fa2dbc5988a5884a7206c2638253154e2a7c56086fb186e4b6476e8d1284a7094c96c4141804a395205ed10908b500de012820d060e00dc5718037004a472a01bc025041a0c1c40d8e01237500961418307004a00dc05e8d9712d2050212ac09309d21c7c29d903a82830c1c0128283017a365c01b825516c62b9473981411d3d0956141830704aa2d1c06f80bd006e00946cb8d1307fa48742778c7f1461095605e8037060e0a0c0128d971a260ff426384e9243a13bc11ec6c10ea6412a05ec037004a0a0c1068307047a3b1c21e9055238a216c7c585910b2a162c43e863b0c8a2d1c2f58647025a050c06f80f50bea19fc31185530ada13cc12a8adb03ae0c1c82a87c9041a3b1c38786c1129600cc13187ab017a27ec62a80d504c1098e4ff8c5501aa02f4130c5c309a2178212ad0550f9236944f08215180d08f601b8025060e3ac411e8283004a024c183803704aa10b48e290931a263e2c2c8863b0c8e17ac2fa86c10ea62d1c06f8645025a02f43e485711ede3dfc1308fb10f5614fa130c753146229b48258b6918fe4694637425585060c1c11e8b4701be00dc87c83fd18fe159a11ec037004a0c1c2ca8cda806f206c01b41eb92ba290a08dcd970b76344a065ca5514ce25345094037804a0a0c18380370fe215245b18ffd1b620c9481d812d07fa131c26e87a3050218d411e831707860e9a01bc02505060c1c01b80cb1916046c07b89a50b1a2d1c2f580df01ea1c7208dc3070196009421e905510b616444d240cb806e00941418307012608340658d9701ee2dd468940cb806e00940498283060e032c08d84dd168e424c3908b0d0c8a20e42c883b08237188c8ce40cb804a0a0c06586131d11032e012828322a2032c1fe811b168e054606f8c7e82370c1c2ca858d134a215a065c02505060c1c01b8ac10f0a2fe48cb820d1a261f242ca920b0e5a2d1c2f58b1d042a046c08e8311142a1ea45084037804a0a0c7c584e90fea2d1c7a98283060e00942748b4709822194049820d104200dc07f8839161900de27485eb168e1fd404980ef0c26098c3c6873c804b0a0c10683070dc2009412a903704c2033401b844501fa43e45a385ed103a1474137850706ae0d741c3824503d61c8a01bc26104aa0094183820d05061b8428e84bd060e0a0c012820d0dc2095481b82610196147413784f30cf610dc68987c90e1e03340bf882f22be40ec5aa85430a96037c0ce80370c7e075c323867f02a234bc415885517f627fc92081f301aa1c8c4bcc4a10bc1215601988df19ca2874523839d13d629048db8f810ea60f7c7118e7b0afe26b2415c855105520be1418307041a1b840128255206e0984065867b086e344c3e4851d04de13cc38780cd098e20ac417864710ab21544a5c7530e561ccc40787050e0e00c42ec855f1cfe134242acbfb155120be26c8fd30c7e37cc01d819d027a150c2f6806f0a0e0824391482b947a4af44f58a410ea62f84711467b804a0984183820d05061b8412a903721f20ff47e881a3033e2d1c31f84ed0c8e2bb49a892d3183d032e1308255004a) (ReplayFast.packedGroup 6 0x1eec5804ae58f52141a571d0fd0bea006400b91dc95b73034907921908bd20864108a9695a3182c5c04ac38cb62ada4f0c72f1e4e2a2a4d6cf79148e0c7451849a58bd20694289497d8c2225ae270877712d317ac30f8513034a17ba069c0d30bb525763dd8a8a92af41ec3a1494b90260df419a4039958a139c11c877508c22ebc802803919fe3fbc8f8493f90e6185c36f48a3938e00944f14855801202bc8408f4d10a315ec29b484f94660094512483f945628cc417c7d11a350f1e1e390b2905b2adc3428a8a90571bf452b482194b628c455b8fb7151515b6142856d0bb11ec653f802507611e8e7578d9d24cd1e465bf8a388eff37e42ee872f94da12bc550471f944a102c527471d8ca6296a38dcd9d16fd1bb63518b788d7f489c55b44cb843e132c3e987328d7308d460346b19f4230441dc46af947e32b4520469b947a38a451b467b9f9219063de8b088c7328cc555821f183516fe26484cb15a1160665d8a8b0c922a5a2b6d1d714c617fc4fa45679c1e0d641ab86a30d3e021229fc315165114ee40a8f9306760c6c44083d711310a8e3bc82a28a4f06941fa451d8416451a28acb9b158a10c459044ef89b612dc29342498726011c124827c8983170423bca8b089b1eec54143f58d72009435f43c9838e35b2007c025001d0ec62e08a70874f08dc185827c8647137c2d78526858b0254048830b04fa021423e42ab9a0e08e458f429186fa0c6c5b8426f8b16165c37b42618b822a32077c0ef225e1d1a12ac5ed01e61b8211ec819102e46d20e4c9470bb9051e22792d28237009451d40f9909e21440d440f7830a060c1a440cd83e2305201bcae91545009601280370046423475d4037806e2cd406680f7004a1a6c01b8c5b0236215c42d87f325b2110468640f7819a009443180f7006e1a6c07c8261047a343207cc0cd004a218c07b8a4510d6296455983b1145d03de0668037089a360a066c037166a00dc07c8625004a1a6c62d80f7019a046c0e48255028e30a41fa4255985611da08dc0250d362dcc10686e10346067c08d41c9819a03dc0e4844f0c4a051c1558a388393113c012869b18b616045188a7d04aa2dcc10680df1f56046e5c28b470c8a182c48940f781ee0336012869b0cd6072442d826f019a25ac0fb40cd889e1e3c012869b1f5a19ac0e487eb1cce216c1fe811b019a09bc8348015002e111c31c802907860ddc3fc9169029a454c22b81f31dfe0bd41c6827e84df09bc012411b8c82210207cc037166a00dc07c823d004a21ac08d8a4c847b009434d816904c208f407e86e08237009401b80f910c6046c51c829105570c5c1bb83c9004a1a6c0b4878f0c4a1f0c84d8f3721fa05fc1e988b911620cd419980cf064604dc95141698fe605a2130d16708863b7a08dc0250d36113476340f9806e046c012886b10c603dc34d8625028e08f4162854b01f228c450f8a1d04c232fc3f98b650c8e18fc93080c312e90986012869b033a334431f40f98c4a0094435886301ee051c11e80df01f2296c51a831d04c232fc3f98d1307fa2b0c1a44261804a1a6c0ce8f3c81f31894012886b10c603dc0a3823d01be0db456a802510d6218c07b8625028e08f45208ce506da009434d82c50a96037c1a4834b07fa085410f8d13140a1fcc3ce90691d4e03e493d85e484ab0db456a8a46847b009434d8b85168e182c3728e6709d9051e3c78a7d144629340a3831d1471051e1b68a3907920ffc3e18ceb1846314c1d483ab03c202d4164411b806e0094435886301ee1a6c8b383fd0fd6046c12a8147004a21ac43180f704aa1a6c8b383fd0fd608f451a87a105024a2211ecce5004a1a6c1b6916707fa21ac11e834884ab009434d916710c621ac5188a5b148e0db418e8c23047b037c5c286e50c7e2ffc7d5411b806e0094435886301ee1a6c8b383fd0fd629f408d8147943e287467288a28237009401b886b10c603dc53e8a4d062a0db4012869b22ce3f441fe87eb068e085445190d31a8d03de2269221206e006465f801500762d1c87e4037806e2ab407b811b23521304012869b055503de01b80f725b2046c1d391ca823700dc556802510c646a201bc0250d36051c12a803709de365c42b4037823609540a380f7004a08f42838a43006e250c516831d04c2295a23bc0250d360c4c01b81f687eb43f44a18a4c87630c74130c3ff004a1a6c23b4255828e03dc012869b23d207ac2778b7310ae1b84590923d0b222d1c30783f483d710f442d4147823603dc012869b10d613bc0f5812d047a09845218147181e1b846cb8d1307fa46aa0a3ca4314ae275c012869b04aa1b8470b8957033a051c5168b4719fe44ba130c02503d61a6c0a581490dc20ec41308a2d0b2a163468992cb07fa1b940a8c1510bd90ec6012869b0761141e00c8015002e24fa277ca79047b1eac08dc0f7004a1a6c08d823d16e6215c4ab86e11642164491e8d97168e1914307843d0e4108f608d8a7d004a1a6c15583a7004a3eb407b869b098208f43d843a7804a1a6c42d826f8cd63f7a11ec0250d36130442d866b01ee47a440d8c5112f9046e07b80250d3621ac4318aaf074e2aa438187530f9629f40f58c0f171e08f408d872b098e09ba11ec0250d36303c0a5823d076310f482a85910b2a4c3c965423d847a131c13043a7804a218c4358a5b01ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c42487310d0206443f390fd159e227c2f88883116e132424580e7127a182c7cb85d906fe0bf472240ed802e006400a82cd125a2ba496c80351dfe0dec65f806104424604076422195d24b6401a8eff0eb6005400c8017044225c41bd8cbf00c20ff4156831522950b3657492d9006a3bfc3ad80150032005c110897106f60c5c156c81b12621bec67d42218052445c0ba8221002e006400a8ae315d24b6401a8eff0eb600a488b88fd00560ab4424884b16ee1f9c166836f043e48a41a680a3102227141a181910916223c2ec892b0ca60f6a156c029222e324c1108017003200545718ae925b200d477f875b0052445c47e802b108a064c79a82ad059a0dbc10f80a3163a040c4088705111e0d2c443892b015a37e42ed83db8cb61a42166c019002e005465f806101d90ab65718ae925b200d477f875b0052445c79a82211202005c00c8015005632fc030904d043a106c3968975101e1c145ee88871e260dec0678e7f0f2a1774331803f0965088600b8019002a2ba496c80351dfe1d6c0149117089e23f40158cbf00c20dec84c817507460534110884703260ab410e841b059a1cb44ba8259101e2f740fd8f13113a198c62a42ad91ee22a420f8247843e040a110c029222e005c00c801502ea053447e802b197e01843f287e711521074076c0ed12e905d601a8eff0032005c00a87fb125905360148b25222d040e5d687e50afe1cca076c42706b9028e409880f0eb62c7442292288053006400b8015014624c437d8ae925b200d477f875b06f600a467d40a38032005c00a900d004a272432980a3002e006400a802513922b8c57492d9006a3bfc3ad8fcb1bf2058432982b711fa17042ec855f1132244445c889d12021c3c01583a319aa363424689c509662cdc26585368147006400a8017266500d657492d915c603b40fb814d06da028c88b8025139200d43248f970caa19442e082470496006400b801511fa00a476b84ff113a233408183370bba076410184af127a2c3487e41038146445c01289c9006a195400c8017002a23f4328824701da07dc57492d9029a0db401484ff15f2230c63f865312e219247cb88630c8e03540818ea108b105360519117004a27242e08ae925b2091c07681f70496006400b801500563354496837700520f0c40a814d066a13fc28380cf168d00d60519117004a27242e08ae925b2091c07681f715c6006400b801511fa00ac01a817519aa24b41bb80290786176c06b88150a4617640a684ff0c5612440ef8555227d05d605191170032005c00a80290146445c01289c90b822d8c051911701da07dc57492d906da00d401289c90b82091c5718019002e005447e802b1cc6176440a862b09221c1c37d84ff0aaa0f6c89f40358146445c01289c90b822ba496c824701da07dc5718019002e005401a8cbf02ea25d466a892d06ee00a41e187f90bb63c4c063838d1f9a04820bac017003200540ba89710146445c01289c90b822ba496c824701da07dc57188fd067a0db42ed85d9044224b42238ad5063a2dfc0c880ad102a141c24885e715a61a0c87e90dd1f2d088657492d915c603b40fb836d0146445c01289c90b82176c12383a308a6116422b815b030e088415686048443028c88b80251392170457492d915c6176407681f706da091c00c8017002a23f401584a70442226444e88b9114a363469f848d1389129e0519117004a27242e08019002e005447e857b0d0643f46c68f97117e2c3444684ab1279114e1d1845315c6028c88b80251392170457492d901da07dc1b685db02c217641238019002e005447e802b07b612ac110893d0d0643f45868f9688a703b41ea81f6844317042ec84a70aaa18bc6c680af031a22f445d8887159e2714110834687b7176c0b085d911fa00ac44c80291dae39fc40a81e5092222020bac0a3222e00944e485c101da07dc5718019002e005447e802b1bf2176484d817516ca20dc66a82b70abe226444e88b912223634246857b138a14dc3c98814848f028c88b8025139203b40fb8ae30032005c00a88fd00560ff41238b8f0b82194c7e5909b02ea17641e083db19aa157c1dc8899080e102409688a51e9a15ec840424781da07dc57492d90146445c1238cd506da43f41fe90dd15c6009400c8017002a00a47cb89c90056398c324863308a6114456d86da8c67028c88b80251392170407681f715d24b641238cd506da43f41fe90dd15c63e5c32485db0032005c00a802911fa00ac2918632848f03b41fe8cbf00c2091a5b1c5e70a0e20525a3c87f0bcd2ce62b08c8d11312cd61bb82ce814732fc00c801700c200540518975167e2c9600b8015003200ec0308ca70e8e2d242f340a381da028c2f3902f03ed028e07680a303ee25462058ca681db254407691170dc3211c34086e121f925460769117002e005400c89508bcb356c74089b10da903b62f28b351e262c94076893c966b00944e48e2f1f2d03b665f801501da43f2592c025139217947cb8ae925b243f432486e10d0231ba2f2d0fd0032005c00a85e512a22e2437045e5a1fa006400b80151f521792586c0170032005401d8cbf00c2182c2f886811f522cec64985e68a0f005c00c8015007601844ac87430a0e1dd437e8930961333d44204b0180c225648d94aff90e22102572c06112b22b92574c817171e) (q (ReplayFast.packedGroup 6 0x2dcc4404e898636033c19b4b73948e206c7c98a3e8cf7206c51f89b712f6204433d83369283206c51f8817148a1d7450e81ff06f62dcc5248e3f128228e271fc80f102638fa4a0c37b147e07fc3ae85f9136e25ec8778e9d13d63a2451b89410cf62caa74ec55518a93a2607a86131d6617bc26386ae96e70dec3d48a430f7a287412589b712f6009451d85c11cfa28f43ef864921de38bc75185d91cfe28e439d8a410f7e2dca73ec863041a30ac739c94d10b5399e523824b1036343c40b8a4506f60c5419b80cf12da399c0b08a3f0f7a26dc4bd805d0f7e19047e18fc9042e3ed438c4e679036343c4aa4e5591ae08aa727c75d145138a625985de9c4f182c49844f589ea13e42ec4e1790c221621b4c5ab152d0c961b483248d8b399436247fd804a1ff2668c36119a12e7e37d8b9e8e370cf438d4c0f8342303a39dc33d0e75372e2fe8dca80cf0dd40334bb7804a08f23a5c603176d074e0a281d28bf717ec8f042cb8e960b2a0a5c7eb0f3d04fe0d28e4e811704fc0454145828a022a07dc0fb0115036606c808a81b7052c04540ab8156022a00ec01d01b5053e00e814e8037006c0a740ff803603fa080c01b0201111622280849c17194c5064e018e3a293a6f9c6011e91374e55b8c59131a21226e7c6491e5d372e2e08f609b63025404883f502d12f764358c2b17b92b260238ac88d7f20b435f498d931a2ada574c8691852369462186b515d136964348c2910ae216c3f8843715d1367e54b8a5b037227fa106cc2b088a08326cec8671b2e110421f820c9b2f219c42d88590fe625326c1ca23081629326c0c7d116390b8e24382e309012b0e5618a989aff2adc62c8848814f0e3c0534d7d9b0230ec04545758aea1cca6bcc5ed0be6182c276416f8c8a05bc0a5806f0a72022a6b8c1cd0c321bc2053c0150fda029a5e5c60b17953596409839b8bf2176a061c427202226141f48c2508fe120418782b9173a30ec061808b053e3e1c974839a9abb458c8b0484d8836355c42642e385c643b2697c3df1ab9159e07a83970acd344e07a85669a1b1bec5944cfb9f76031c4a04cef8bee17621a9d10f08621d0c289835321f533ae0d384c2957320640118ab9237e35cc8a2801499cf35944f48375143d2ae630a80f31571338e6118b9299c347449604cdf89ce1cf2183c85b172a0c1c66ec44100291ff621e81eb10b2165c24d87fd214e0bac7cc83bf07da030c0a7467b819e19ea66dc7ab150d3356350885699a3102c22b4035a3ae388c2ec803513ed330e04981c50d4642520ccc199212933065288e2313d9328e6518a929663296c4ff8a31152e2cc45234cbf8fe21fcc00a4caf8d0a3472651c9fb1c5e2a1a64ac9f9150a3e945484c8d84662cea63cca3b1c5e27aa636d11f241931763398b4e98a733bc00a4c518b822a0a61bca4f080a28ea062c0c5011530b642c81a710ad308e308877709c23c4460fc5971259306642d843700292fd61be89e71b8636fc1af8bf51d3930464328c8b1b0a30265e68858980f11f47998bf9a1ce0d525fac433084e286c0328a0497bb2f444a18bdc8d4b10cc645894310b21a94172801497c3073430c86f892af255c39e41af8daa06bc3694bdd8d4a00525e9cc431856338c00a4bb3932a00524a6c6a517651db63b6894c979b165c1fa412f8f8204ba5d9c6a700292e3e2c98b81834a00525bcc7b11bb12dd663c8337004e0cec18d83d71f692dce3a8889d1b963ed229dc37303fe1d4437d871918f20cdc2af84a9102614ea2aac60101aa0df43df8b730bba2704409855496e703541be80270e2e0a4419d81651f692dc60cc819706b92dbe37d870104552bf657e87a096c71fb46bc406787b2019a5a3c3871739242e21c890a967f0c0c3b08258964b19245464b0d865a177a580c7a915052b961de83b7033e112a571c441087e005256dc6b500292b4e2ec88190509271618a923e8d7f1afc55446b19a661ac24d2c29b077925d65138d93147925c63828e0a81db10dc21a80ec92c71a8c822493d89ce24c62f5869f125b17bc4d285ea897b12f492b492b8ee6144e30f851291fb449c4fe85ff14d523de3ae8a82910b069482f482b8fda1ffe3f780148f27194c53846e1a0c60ba4319c42b002909b613684868bcf01bc33c830d2669118639f84610ffd023e2f985ed09c2188a046c6fd0199022e045808f011a00522bdc5630f3d141e0e685068aab05940e845078c3235ea265c6531519129e3298a8888a717442f943db871230bc1ab437f90e22d3c240436f908e2ad21a6c86b1f050c3e15c830e864328e418e8a2285fb20ac52941d5808e383c07a8c4d03360752166cbaf007208e45628b2103460d62014d1650d6a1acc01442ad805e00c460d897684431de4032420d802a1a9461641f7900e117a0a6ce271272287a030c445002900ee5278f4f141900d625789ee80331a84106401792c6299200ac061110a005c00c8015201a00ae01585e7003200d488b8015002e00ec5804061806a445c00b8015003200ec0158ae50bcd00d601a86e080bb0cdc1998161056e35c201ac0170032005401585e700761f248ea402b8032005c00a8cbf00c200a44ba8b3f029900a657492d9006a3bfc07681f707021d6c5718029222e005c00c8015007623f40158cbf043e102c02e834d1fca20444098321177e) (ReplayFast.packedGroup 6 0x28d451c854f8c1e2d1228bc647257a291c3298a3b0b9a03544f58a3901124b2c34b90570c1e18fc5c2924d0bd6067428b858d20d2153c95f87ef24c1273683281be8b9b291c3298a3b22d620745228089146e17f441a85cd0b8a0c6c2ee8339066a12840f9837b10ab1c8c3c3ca050eea003a2e6ca470ca628ec41a8663257a09c40448a37136e25ec3c384a30b9a1f0c44e8887063220540ef83388f0f45ac5228089146e17f44e085dd13d6204c51c9057066a0d9c50e427184e228fc40d9099148d09c68b58a45011228dc2fe84af0f0e09c40a3478781ae0d9c18a90830bc109c68b58089146e12bc06b8a450bfa28742ee85e10b8228e40b28a3b1296273211dc6550bb107261b383151f79046e3f28b4281db102c59a4089947202240768a410ef628143b98a3f0e9245ac52289b712f6343c1bd881d1c7e20cc74e8e6713d63acc50e40ed811203b450287810392292408d9216839302243c0916b0e4a003c51d86af0fa2351c51c84c7108e291c340935717ed0546347840f109503b6076833d028e02248b58a4504961c940078a3b0f0e206c42a8a47146a194c2e08c5513d618645a28a3881db02243a4916b148a0dec1258725001e28ec50e8ce5043e2c2c60d818f0f0e399c42a8271147203b4524411ba2d60224392800f1476170440d8e571dee28fa044ca391d4e2904279916b148a26dc4bd80ed1492046c51e8147067a3a8c0a8844f011228fc3a68ce50df635540fe881517e2170c85d8ec31e3a1cc2044c147067a45ac5228a3d136e25ec40d87df19ca291c95e80891cfe426441b8d551d020f7c0e4841b1df626c41b541c99bae21220a8cea7148203b4524811b028e40bc51a411b9d4e29040768a4922d62914305811b067a07243d18d010d0205420e4c11b1d460cf47538a4101da292422781c910363394523823b1f7a09c684c833d148226dc4bd927f0fa233243e187c110922be462589530206203410f8af6847745ac3a98a448393046c19e860b1d4e290451f86fb19ca351c5238f1f165228ea08dc60b22d6291408d835f18220e7208dca1d0c163a9c520916b148a26dc4bd811b168a27ac11d8a3f0df609c45238f1f10e228ec06a86010b82315440a86470caa0c6c0e48ea1067509c650e8d470477182c08d8b4513d63a9c520916b148a206c523860101aa37e451d82710d2e2e1426384dd09b203f407d854f20d208ec86a92b10f4207cc3e48c630ea632e25a2c3891a25046e3058ea7148203b408d4855903640c4523411b949245ac51a8a41148a1d4c3e888470d0217ac70784c713d61abc395881b102221b452340ed81da046c35085eb0bda34dc4318a4710d6009451d929f1f95046e07680251476051c5fb8ea322d629143ef8a3d028e1704523864d067a26dc4bd85db10aa1f045a2868102361a1c15b81610bda2be406f8acf19ca3e025fbc147067a28f48b58a45136e25ec40d8ce5147e1f7c1b386fb0e9a170432485d90bb639fc59b84b101ae073c85a88a11f6a2384112822320f103b60128a3b0bea182c3098a3d17ee27aa014c0ed0052216a5fbc64917ed3a9e51c8e27147a307c3098ea71492009463c4c1f9726138460f8ade9d4f28e47138b9309c21d0c10a87c90c26051c8b58a4513d60dc44238681011e037c60d4e2789c2389a751d16b06ce291274fc7151fb1395e0a38a1d1cfa2f426d7c239188a0e1c58f4d918d1647626a1c4e11a8508361068d9698232874689814697e307e471f8f92974b17045d24bd197e2290a5e4c1cd071212124e6d05713d5046e34486830236292242ac5c10c92176c41b81610bb2157c4db82b7113222e431680af026a060436a407f8b8218b43158855026a01fc29b47e78d4603cc56841d18fce07424a0c7d903a31034424414783a2051c88c8a448f1721a43c5843310b2395c5e64515906636ba1edc6810bd22f22131c68b20ca1b520bac68b2111051e0e88a3d143a098c0a38175011304142fc865b103e20cc40e839d01aa176c4098c790bc2318c007808882eb051c2fc865b103e20cc40e80d50eea176c28a929f1295051e32d881f106620740a38a3502ea08c63ba851482eb27ac32d8147146a27345248d85147242bc07a83fd085e0f6c5ac81750f9208c46bb8a3a8a2b14546224263940a0dec0e88a1d147a17e4502865b136e25ec0a38a351282204c2e08a391ab628ec13189eb01aa318c2f0855f1c71098e0128a490712361407a83db06b21f246c8900904c608c24a0c5f90cb6017c2ed89eb106e0cc432d8147146a2734524876b128127361c484331bfa28e24a0c65b028e28d41c48a3901ea0f6c7a183588cf70e3430981d483a3291c51e8817148a17e440d8a3f143a26dc4bd875d128228144e681d11026170451c8e3f147608040fc80251c5a2924475867b146a398c320467b948e205c40d8a3f089e0e1c33d80df01ea27ac8db80d507c6057408549cd947a25045028817148a28741ce8377146a3a7c52486b9086621945e889cd18213a7e40b8a4506ee28d41ce835f103628fc33d80f5147119ee88e83591dce29020e8ca47103628fc40b8a450bf243bc4db897b0cf60c6c06781d08cf726dc523881b147e205c52285f921de372433d8201113225ec7e481c916e70cb440a467b948e206c51f8817148a1d744db897b0cf61c6432084a91d12))) (q (q (ReplayFast.packedGroup 6 0xd9c4d948bd983e0c5c1e786530ff226ac4e3865b139622f406788dd866a0d9c4d99057138522f618b881500e601c40278967117a237409b8257202d259e18b8815135e259c02883cf119a31cc66c8c0506ce26ec4d98dd5110e1c1c7c98dce9bab1bfc3828dcf939e08c44e94c738e2631ca60fc6530ff6228a247c48f1d2d2b0e2fc8e7f0bb243bc7da49058546008a3bec0970029168e06e801d23420d5a25fc23d14360dec55a4261865635920b7c5a30d061b4a09fcd651fad003e55b87bb027e2adc8f5844915322ad456184f3156e1f0c3e08aa313c612fc0b78ab70f861f044f18a99156a2a8c2798ac3097e280484c8899120a17e43be8a7f0bb2184c40782610b861b4c00785a31012201460f84cf0e562aaa3bec9e309e612fc5009099113a24042fc844f0966170c2ed80c70daa0bdc53f81ab1ba2184c6ea818518fe28ca25fc5f901aa176c84c91ee82df1a0454c85f915862adc3e187ab0f82278c5009099113222e44888edd17f612fc6e7877d002a152480a9247199e05ba6e7cab7151a09846fc86831b1a176434ac48d0a6d12fe340842b15da12fc6de413f956e47ac2248ab70f861f045618a99156a29bc2d58603156e113c4f18c6f0db61a040c388370782057444c888d1246231c0dd81050c463b747118e2f14fe36b413086950bda15c409f8014801f1dcc00744498892297454c9035156d2c963438dce8e371c047e244499e262ad454c91ed24ca008422444cd919e080a224ca4914ba0f0c55a87f914020cd40678ddd14ba292455a8e691cca30142fc824b0786278c4d3870f0eba1efc0fc8947222205ac32386591c8a2c9444c88d311023f2422484cd15563c741c6871a899b3cb46a3872b099a39ea78ec24b14ba1c94683871b94661c6c814822a88933f7c2244f1390f62ad454c89e3134e3c4c40d8aa30eba49942fc87bf1e3a17640b581f91c7d3c7654c8ab514ba499478e8aa30f7e17e473f875d13c6269c5f88fb49e3b035c6b28e629e27191c40d8b2510824314789911091e3223444e88bf110e12346c646ab83fe1dac1bd87bf1142227447888950d560f8a789c5430cde479a788c0f506ba090477380149dff4b8496783569dcf183c4ea4ee382ba05840884edf941a1fec51d4edd97f62922161c2c302ee01ba6c1cd8310913b4e3298a86998f16d425d852c8a3f331c50543f981e61bb2160cddf072e0734242848107f20b04037817b02ee1be47dd851f00993b3e4398e8e9c2f0edc21d84390029334e6698ceb1c2d3b1e2c98cd29d631cf427485ed10be068c2614eaf917e04d43174eab8f9a2a1a753caa90f962aba62ccc59155136765138a991b322b82691c83308ef206423b4c799032348a611c4a90e312f9e3bd8be697f310cc1c481cd179212041608bf897cb1dec5cd4ad78fae3d6a495c64d15ad1676341864b0b3a1b4a30fc5c11bb1169627082d50ee6308c3a1895703de367430f8f470be61c8407f81a30b4a3a3c1df80888c3f36743b9874312ae07bc5f28adb0c3e24ac6258ceb0d46068474783bf18f228f26cecba90c2636726d2cba90c2613846cec2d50ee603cc2f585972245365e42b8859087e2b6a179c86305e504be40c812e9b171a842f58eab2129351e3ea8ece8333024c0cc48678ca62892272c3c1079e0edc8b5412f902e2744097908d0f76279225ac2f1246110de42c8857087e2532106d143185a1b7400a412f825e365c40f8d89217d04be097842d086a10cc21b8ce5129a00546d2820d0fea362a106c12f086a25346d284e4825f04bc433820d237d04be097881f217d04be5298d9d096a04bc8468d88825f36748b587c3004a2a0c8618993139e2a6c6a388150e0a1c1c0978c489b3b36746c44ea38ca62d92739c0d513e50c1e8688e7285e70c1c179894c9d4301948b54e9d89ba14aa6a9c40f1aa507561c681d493ab1a8c4ea4aeb881e2baa56dc6b315b5399e32b8d589caf409437a4d8ba32e20546a3c02518a126d61b289b49a6f1d8c2824cb9862a3fa2647c83508ad1d066198cdf01f61d0412084528cff05e433f4c4b8d5a1aa400a4c11841e2fca5fbc3c10ff10c7e18f8c8e975b0e345a24b738bde17ac0798512968b03d45ae4431885e10c400a4b1f86f227fa42ec94d10b9215642a819d0035215695f819d029d1e1e27485ea84e32eb43f29042828f2c7c1aa4089a2d629144db897b011228dc2fe8271028e206c51f8763095e145c2ec85dd019e15843c3814710361efc51f478791323f242e6cb730e31145e25787630bfa203c38c81ff040207e47168891113215842ad85e10a0a03540204147948e09c48b58a45011228dc2fe89b712f6207428b8147143a33941b38e7f106e0f7c2e687872122176440a889d094622d444381e5068e0d2c0c780e68f0f291c8b5881d0a2e051c50e8a45011228dc2fe83670b9a20dc1ef8e7f19ca2fb42e085c3147228ec0128a491f7a3fa43e08025149227ac138916b148a022451b85fd136e25ec44e8efb110e28f40eb86970c1e2e142f58d8b02e51736138916b148a022451b85fd136e25ec06a89c50bc237e42ed81f3094212ac51d87231c721e1a0a3c51722d620745238271148a022451b85fd136e25ec73f814713d60e7406a85db0bc237e440985c3094212ac51d8c6303e63bcc42a4147867a051c523851717da) (ReplayFast.packedGroup 6 0x219423489e2923f05049824469813e02842344761813e02843ac8e9a88d31f443a9880c8117022c03741d58282027c04e8761137611a422e83fd03aa09744d7809b013a0d541ae838d16ad0756038807300a201d4027805304ba26bc11c8e11042a1d844dd814108d239b44ef81d50ea63a8c57a8b8088d3270c23481d50ec226ec0a0825d135e03d47738f590d3e00546e083fd260907563b0825d135e272c48f85f50c0e180c4d589bf03aa270a48fc7611376050412e89af013e026c04e89c308ba0ff48578ac88ec31d844e148df839a0e1c30c87810a0e011c6b6820b01e2331c037817702f20b1400a85b31b6a35c23b0c07100e6014403a804f00a61d8412e89af070e0b3470888df123e09744d78141013602741ab90af16af037c798491f80e201cc0288075009e014c3b0825d135e0e1c1668e11123e237e1fe84331692278a3b0c76111be270c48fc25d135e42bc23448df80a2014c038807300ea013c1fe843313c6237c5a48e1091bf10cc4f1843107fa09744d782391b9e3dbc74887c9123e275a3b0c05100a601c40398075009e18743b088df13c52b2664189aa8ec31d844e5825d135e21ac35c894d15ce322c4db89678176277a3b0c5f90282026c04e876101be043c4d580f513851d862fc825d135e0e1c03a807300e2014c027805116ba38443a68ea316ae278a2c7c09b014212bc69b44698c0226aa0a0c76108d2277c0a0886513c6163c4b388df9b9e3a8a2c7c58f25f911a62c789cb06ce26cc6e785f911be3a8c45141418282163c4e5825d135e0df41b389ab13663b6c6f085f50c06270c4df80f5215e11a4564414192ce3af40a089c29d473a8c7b741418b1e272c76d809d0282383c309874b137d050612e89af0b1e05044f1835f1bfa09744d780f5128a312c4e389cb07fa2d620a0c433191621640a08597179a27648a64edb80ea01cc0388053009e02840288681138603d4707881b0be6184c30e84c7189e26fa46fc64d11bd163e4b3858f1d7b0df44d5458f8b1e09744d78377137607346e78f6f0f923a8c4f1886b08663ebc42e4ea38f9209744d7809b01421f444e982390e8e2e6c263877b0a0626fa6e7c25d135e1d743a98dce9703278c73e89d6965b26fc3b18f648b1f163c3b0c3771375163e2c785fd137d163e4b389c304ba26bc30089ab008e381a12ec58f00e201cc0288075009e014c12e8e111c42276c3ad8f628b1f278c038807300a201d4027805304ba384471089db0eb6027c050876113be2cb405d87ab042a087c4db89d7136610f4406835d0f921e843cf90550532163c5c04e219e8a388274dc7d110193a5e06a8f689cdb0f6479b4e259036277a710c81713bd35ce1db8299029235cc00a425d8ec2277c03a807300e2014c027805104ba1eec30e425d84ba20644ed876b165a085439f87c91edd2cb604f809b06f638923b8c8a710a91d8674d8761102e276a3b0c7610e1e2cb212ec07500e601c4029804f00a21d2412e861d0ee22cb44ed4771902e1dc24adc0fd22191dc63dd89de84bb38843b889db0e92027c04d837b04ba08544ad8f6e9cd31d1c88683589c431dcc4df87710e92131c4ed85fd1bbb026c05085029bab212442381931b1e261c4e18ace9b1f1a3453843059fea0c126a1c0bb14912cbe2fc8a98830704340c18110917b0c3403745c78782446a253c60b1a850f4e1d88814875b173c40a4373911a22741e888bf110e20542e3813685a7048409286190099095e07d80c4817722f40ac82d300f20f4c45888b921322ad478783cf106e0c5c3fd80bb0672173c0678373102a095c1d542d39e1e0eb205dc7bb079e20dc2b087c30f5622f418b888d11420f4445f88cf11c2205410182d30176129a1d6c3ad0f760f3c41b85610f861eac45e831721320f4c45088b91162233c1698373066a0dec1018007094f076c9534373a1320f3c41b83170b9e033c40a813703160dca1d6c3cf00f220dc2b087c3117a0c5c66c833906be0dec0b18bf5111a228444e88bf11c2173c067881506e60ff412b89a723ca341c8298aaa84af105c20c825707590dce94491ab06e6095a03cc8bd079e20cc18b80250f0620dc2b084a71b1e2cbc19a8079056a223445088bf11c238043d582d3015e37547e581369bab01f42018edb25110b4e1e783170756405c1698eda9b1f0f3c41b883306ee3802253c3cf02b220dc01284a69a4721ac6148dd498e71a844358d8f1a452ede43587eb11b91e0e3c18bb718e6375643588dd12861fc40154d2390d6310c4a1801498e70f3c60fc7ab004a307a5dbc3cf0f5600945db8c1f9da620da5dbc78310d630a24dac6531505266637d8a7491bb216442b843512991e0e01283cf1066160441b43d1856a442c639415982b208f41e88833025e16045fd43d182b22eda1b9c07d026d05660ac87bb1db23b920acc7bb02b20dcc01183d1044221cc40c83cf062e377c41889f70c2e26d43c18ef1009628a40f98f0514210f461e7831706be0e541cb833507a20354736415982b21eec75e43d1879e0c5c19a89991c410dce7878d2282b32fb420291ab02b21584944831707a222f41e78373015e228444c88e111723a8c2e7813700fa095c40a4373866a0ce41b981db11421eec26648bd97f622f47a289da917b194c4e3865b13960f3c18b87f9135622f42e788dc92cf)) (q (ReplayFast.packedGroup 6 0x25dc2058ff0805b00044cb807912e6261c2608983005a264c1c982cd04b500b6188899f0bfa00b4019807a84b725dc156831106ce267a03cc07906221dac4cf4079930e0c444cf837b00f225dc12d850d12de0e544bf881b134640d4818898f20ae262a1cad05b12f602ec1ca450d8622267c016802f0c023daa001c00312e6261c188899f0002265c1bd873b0559000e001898f004a262c3248311133e261c2e08001132e31544b78bad12ee0d9c1564003930e0c444cf8001132e00b401986a11e8e260c2fe80030e921dd476a89928007261c00089970d423d1c4c18311133e14344b7837d000514363078b3d00e9000e188899f0bfa000a260c77b09c2184c5b9407b8ec63b52000c07b0002261c260850d13261d3c3a8898312e6347c69a86110dbe339c15644c180f61304962450d903201ea1a7c389086637f203cc03100f101ee4cf850d134e1d4c4c38001006200bc0198c710e621ccc4cd88110f922f4c42c897707fa0d3a03cc02f183501de4ea8014800b25bc300837d000700b40178f6a80030c444cf87530a22269c012898b0622267c0188033000225fc6788993103640c44d14001809e14444d38025131621944d1886b131e193403d8005000601dc000807912561eac6ad92c50f823c24446880f1d5d1446188899f0a1b00c4019875325b90c4640c83111325130637d8f06872b206c4d143118f76205c4d142658bfa297a091c441076e0a4c1dc813b00de07546b4885b04ca20e42208d19028a1e7c42d886310c21f240ca819d22ce0094048809310362afc69983110ade127c2de8bd7098e144428683b1024632544cc872a86232afc2a98489004a128424c8db7160a0ec453a85dd0bb2476c188913d15210c460278987173e1bec38c82b503b238c2132c44107720edc0ea8d19028a04ec6b4885b10c62184149806f033a0244049883904ca12646db8a7a84cb15bc2de8bd714f5075614d8293028a04ec2a0806e814307040758d7a813b205c04e80a0813f2b84511409d813e0e5440b809d103208f48a2877919c607546ef861516e62ae4274801501e607042f681290d0233ac42385810f921cfc13289a10782130441b8a9714da1cbc67741d58ef2338c04f82a3102e027411e914503aa139c274801506220264356856d0b1e18343e4873f046649cc322863f018a150c33f460d902e45ac70a85d182b245aa2c7c09f0ef2338c02581d509d2451400a82a306221ab440b809922d6139c1ca87211d5218fc119864704f607cc5fd92408adb07142b6431186220714351856d8c1a21cc84a4311902e206401ac581098200d42b6427f88ea097613e827f046642c20eac77919c6205c1518819228a2c8c39e87ed002a24b42fa860d03aa1604260803515a507565aa86ad0e422d44754409f8ef2027c39e87ed04ba24b4306861503a909763bc809f0e7a1f24151809d1b0608f204fc8171032027c188809904b90c468b5815914f9027e04f91450ef2139c2748ce3002a012c0ea86a30c1a1bb4754819704664254412831083ab0a8c04e8817103207542c08cfd1041075604c8b31253e31e441b409f854602748a287790732075439f82150466027c40b881904ba02648b5815914b6440c518425d828229f204fc09f2201075611e87c90fda005404f8d82828333f43dd89b4813f205c30a80f310621bb443c409d8ef21fac04f9145013a028640c9134813f1cf47638cd2813b1fac56d8b9710463ac204dc58117d901d656d915a80e7013c795804480e3013c0168afa80a71924674404f809e38844ed40518ce62102027c05100a601c40398075009e026c30e89ab0f921ea43dd89d713be163c4e9809d13c6247c4dd814103aa26cc050821513c62c544db83e90f921e7c297809f04ba21141dc812d1ae6271c2e0863084bb05040ea89b3014208548c1409f814208540ea89b3028211a204ec0a104ba26bc11b821503aa26cc0a0809f013a17441fe845d16fe26ec21689b68ba3028442f911f1385163e028805300e201cc03a804f013618744d587c90142075439285d0813702840ea807500e601c4029804f00a2026c70887530b1e275c7b787c90ba30a5c3d0458f80e201cc0288075009e014c04d8e110ea6028410a8af48137028410a81d51366050412e89af046e08cc18a809b137e0d2c06f858f0bea180c4e589c30ba217b22c7c09b137e1da412e89af1ede1f243ba8d271bb9026e0a0809b013a259c6d289c288d30ff48c140a18ec211a44df825d135e026c05085fd0b1e273c89084c716591d86038807300a201d402780531c2211a44df87590282270c56489cb013e02747b787610f921f2c4f189d70d4231cc42f8cb513752cb63b48502959311a44df86031592273c050809d0db6196c7124ac9965a11a612e89af08d2274c59d89c293571d747b748a381be2b42234c4691145247e0ea89b30816247a451c9bb0282228c4d58e6d13bd26ae3a981d51366027c050891f07fe102c4db89e310c620343e4843691471d4c4dd81d51366027c050891f07fa102c4f1880d0f922b2442f4469813e02740508469136e1d4c40687c90fa2278c451842d10b2217c432886b0d02277c4e5864d0dad259e4d58601190511a64b3809f00ea01cc0388053009e02840288469103618743a6880d0f921f444f1885711ba2b26340929288d3) (ReplayFast.packedGroup 6 0x15f44d142b781aa27ba151c819054504d6057815502690a8e79182a308ee08f434288471dd2196c41b82b70fae1eec3e08a291aaa356c30e42a3813245ac1518022894f22ec3b042a3977a46fa054c0a90eee29f41518a9712fa008c35f42a3815229f430888191542129c23b85c10ace1cbc1518aa913aa2e9c18b8a471e962d4a397c0a914fa159c49f87771ba625f4554456794fa02a425384770b822064550856714620c543978ba715511cbe4be80a88acf29f4054897d0152206455092f9143229f425384770b82184455486fb1f263a1c3df87bd09522d5c29d8a5b10e6159c58f84770b82376419d8a4707821dc22ffcf010baa14ea1cac14507710d8e774876084432d5c2ee40a981520d8c1c88777044229b4416861b1a2629f21b1ca6d10322ccc110c0a914da2064550890514324be43b383950eee02a44828a19013245ac55b8e1304420d8c4138023044221cc054838b103224140268099242a07346c282c1025244346bb843086c7206405489051bbe4852110c7770152241404c8e8f22d502a61b1809922d602a42ff861b04421ddc7474363815217fc30d8777105a29b2110cb51044227fc05485f510321cbc64a42218152185453e40a990322a8465a82211432027405442218eee2adc51888191542088404c847706c6296c4c68303177e3cfc668868f0d1a0f541eb87610f7a160a1b1c221013228c42ff83630eee29b4416839710322a84125804d19f629b2110c24b196a17fc3bb8ab722d638f452d839722d63b3c1108830918f231c0de4cb59462008c23b85c110322a8477b8aa88bff206439789ff14da17fc65a8c9581aa325265aca3113fe206455089a9167a2862599c9ff01aa17fc3978b32992b008c599cb3308ed31e64b387189807259c32048c78cfe231a48ec5ad00b624724f2c7790c8120b654b8581105a3182253c4a700451dde3bb89e493c31e84121c2e704851dde3bb89e119c629f23bbc9e10eee27925ebce5d09012786536812f152e17dc0128581103227825dec09d1d1d2e5e3e18b818f82160a5bfc74f0f8615b25bac6cf08bd2d760b6885496af033c06b89b49043208472a4b558f7645ba5a8c819167b02748df4b39900a313a2cac9f314760df460544ed89da16543cf4b3594f62cc63ae8a7487930e4c1e44b2d817628f2591c0bb011106560ca819d02510afe13d82bf04f92c164ee8a248ee30e2c5ce84270ee2446a57dc873039a300a57cc7d70ec12bde3a7864095df17dc61c481f912a1d4223bc81f08ed2b3e24e8ace903f207c71a4ad38f562a2a567c4e325cd2b2604a809107e92b0e3a888d504512afe5a78afe95732d3c8c849e392121d424efc05b120524ce2f2893288871f245d740c586a20312030c44300c1276e3a78e0285530ebc15483aa93af454c50849d38bd613a484a49c39d76270a457c095070e10c445749cb939600524e7c1fb07be25524e5c43b1995271e55683671459270e3e68aac8fe33ffc86e87f30fe233724dfcdbf142e0d8c51745418a821e7a4ddcb0b0a2126664cc8a76936f1f044dac7790ad926ce7248a7886e71d3c2b6404f85ea432423f40018002013c1b943d1809e0f424d8c001009e2b0a4d7c04f1ba105ae027800102d523c6000804f11e11aae02786aa8a2f0004027851681db000402780ec935700040279032934f00040278d46934700040278bbc878f013c1e345558002013c2aa4641809e19020d7c001035d268602780011de514ee000804f0a7516fe000804f0b7d267e027800116e91fa602780010fd1266e02780011669265e000804f1f69264e0278b3880bb013c02e43c580020f12192c04f00020c92291c04f0002148a4c7c04f21c5262e000804f240d134600084d0930f013c57b4983809e47fa4bfc04f000236ca4bdc001009e3ab20e7c04f0002073a290c001009e1482333c04f0ccd25de000804f2645054e027800102a525ce000804f20dd25be0278001267d0b3e0278001059d259e0008fc892a700040278e4c928f013c85d492d809e0004854491f8002387a47cc001009e251a454c00112a5229602780011f3922860278f90913f00040278e04913b0004761489b800238b244cc04f1c89223e0008ec88d8b013c00086c4911b013c000889a911700040278e7a9113013c0008e92910f00040278e389107013c0008de8910300040278efa90ff00044d848798002013c766486180023a2a411c001009e375a410c00111150036000800c8fff000444447e38002220a3ccc001110d1de600088808ec300040278ace8ea3000402788a88e9f013c00088a48dbf0004027888e8cff0004027889e8107000402780828c1b013c44645e5809e228202dc04f00b5163e027889c8b07013c57c456d809e2262288c00110fd1436000804f11f10e6e02780010fc50e566d4872f0e310c4693e8aaa814f1dec053430f96c61ffa16fc6810d461a7c2b9884b002a0a6457742ad838203cc092425b809e000418e8ae11b2610546f78fe91f7a160c6eb8083016e02d447088151a0a0ebc154879882af184c2f5407b85be0c3a03cc0011dd21792019c76b141500c61d483af02ae0622017c5c10c920e6a016c86b0d421bca002c69f0d460052000c311133e00040024003870e0b32000c07912e6000c4d38311133e00044cb8031005e261c0168bad12fe)))) (q (q (q (ReplayFast.packedGroup 6 0x2aec303867b13e502be1e1847715120ddc22c8317066a056c6f884ff180a0ea462481db030202bc56e82c88ba3203415a855b0b05159e23b8a890ea623dc5428b270ff227ca1c8c7070f31086654283150ace34bc23b8a89151a0c547f481c92132174411282190ec20e4473f88788433184423b8a89151a086418a8fe921321f945c587c1130e2032308c4770ea62a222e8c47715122a3418a8fe90392426460d85d10ea6040a2e8c74f0ec219fc2b68391116e39fc2af8c8101cd086618a8fe90392426405d875b139e087c64881030ec223641c882891cfe086443c456788ee2a2454683151fd207245278a852132159c506875b139e087c08185a38e9e1f042b6456788ee2a2418a85f90c0227cc54081cd0bfa29842fa8a852132092c1c985071ada037c0638c1b0f821eec3e18337044a0b0227bcf4714c1135e01284cb9a46336a054cf29004a3902011c0230151084e3b984e101fa03ec25b8213093d131610387751bc5112e1318e81134501e61318078884b020c21243f98562160a1eec64d18dd0eee43086d8876b01ec1dd4399896212a429d87bf16ad0026004857c872f089c20383468723198c2c1438b881203dc22c428388ee2a240de86650cc620cc41a87c307160a0c2c1917311a60dc43a9895506663e6c18c8f2d04521cb2141c38b0cca198c3e1858f119a160c44987bb150611dc54481bd141a0e5c4aa8867158a0e4414180670676131c53080410bae14021cbc47715121da45308b05072344e4538438b8cca198c3e1858f119a1eec23b8a89037a0f441018319070b0eb48354371900e0ca44d342838ba60a0c19a432988ae061422f42df8cca198c1e888148583225c2c741dd88ee2a2430080d506fa176c0ee88350675077623b8a890c0203542ed86650cc61f0c2c788cd0bba1284419858103e6077400584a30952122c2478491040629845418315037a1dac3d58867149e3b4c5ee8723151a1dcc654917283bb035430085db0cca198c1be87c30b1e24044668583118615b416083351efa07743bc42c18c0203541be85db0cca198c02f85dd07b20ca440a8e9f03be12cc1018bd904e73a34867418381aa11dc544837d10260cdc0f9894b07be03442e285c3101e09cc54185fd0ed21f0416089a10b06163c2508a0d0f3207643918775150a1cc439684f70306269a160c477151203542fe85dd0bc220d44a542738bfa12bc2ee8af10cca145a0dec3810606323c1c0830305821dac3e0865b1066160432382730f863e7c2b685830b3620d4461891b08be06ac0c281bd06e2211c265865305be16845308a710d42182c37842df85be1d3a1b8c91b115215dc16fc2d704a616b2160c3dd258d09ce1c087c1060609cc0c2883508bd09ce16d83fd0ca62dfc41985810fa61f5c3e7917309963b4c8b386a114e100b630781cd0059094e1c28e5e841f27cc51d8371082a0c7481189aa83171fcc56d4159862a3e020a0c08311d104be0a88f750e9d03be06a89fa813b135c1294099815a0d2201ac01d02e5008e01a8099103204bc11e802302822d541fc82df002a02741cb8829126e0b0204ec03501322d541fc802305be00540ac809d009a186c419818b041e09cc17382eb071603bc0938b850d6211dc787916a871700d404c8b5507f2008c16f801504e60b9c04e898910324ac46c442df8d3e0ed2160cd890f761e845298951145109ce01188191b8a159a107c833006a056404c809d00462d540c581411032013430d812f1b0e40b422582e90acd062e026861b10e607346618fbb13a604a4699869f0bd20054989818b096a02143a3418b90e6186c1df82c08283008c04c8159013a013401a8819025e08f41c88ea1031643042138afb1f7608fc1f385a28047026404e881902b200d401187891bbe050204ec8191b12027416f84770ca6026401a83990c3605645fd883719fa45ac1e088731bbe07346128afb266a0e2c21582731cd6005434f826f0bd6244c5af40999032056404c82df08ee170432987bb182227da04cc7bb103227dc06a8159041e20cc04c847718a21dfa04cc035025e08f404c8ea087172fec41b916b078202643b84159903205642e842df967a008a0acc83302b244d20c5c09908ee194c67e4159906600d404c84770ca6056449f818a82b300d430b896b013211dc329883302b2062e5f684c482b300d430b8f4b013211dc32988731b1205645fe818b072e0b7c39089a507720ef414986e085bf00d4097823d05be17b20c5c8730c2e04bc4188c2503161bb400a418b984a481400a8d3117a905661c584270ee20d5c1aa83e710aa4bc44858244806b20647918159006a21a43dd865b19ad00d65aa803502b23c8c35f87bb14ca1eac54e8ae9188618440c586150d02358442b84b50bd91afe5aa81591e46351456d8ed922d6471c6c4461199e6294a2bec9df0965159e3d08d8889cb24bc56d444589ca111442f44e58fea1fdc05e8014888b01842748f530be5062e32d8c60806b20640ac80350f16062a151c85b1c5630220c5cd2b206a3c8a01ac18b1032056401288330546351401a42a38546056401284770d662b6c030835505ce13947e542a382b220945e98d88831705641c8861501ea383c6fe83590d6611120acc2a3067a3c8c11e865b02b245ac04c84770b821a1481a884b108e3ba4315862d0316) (ReplayFast.packedGroup 6 0xac02880a9908625343f98a870f5602a458040eb8cc62a1a015c02b151a03ac54187a9150e31cc53840eb80562a3440d84d7151500ae02887c9041e2a2c3e187c101d635642c1884900a21f241078a8b0f562a1c0c082b9075a1f0c3e080eb05922a143f68219144a106c3f7802b02fe1d844238d8f0c1e072a164c477151201443e4844f0ea62d24423883703260f842c1856d11ca0b24512841b11521d3c4068103043e0c12164c38920b229c20e5c7c90fda005410c8a250836072a10cc3891dfd072e6448dd481d7083c54583ad039a11dc54480510f562a1c3e487bb1506060415c83a30f821f0c42186650b0621244238193043203ac864847d05ea0b940e5859b0b1616e440688011b4a1dac6ea8a0d1992341c51240eb80d603aa10cc477151201443e4820f108e2a2c42487c30f8219942c18835075a0b24421844f07260e245068a250ed60c5420d8219066a22a46ea88a10ba6175c27e84f681d71f043e186650ada20d402882c90f562a1c3e4818105722124423819308c60cd42e782c9066a033c0638333039a014440a82df03ea1de412584890e0a0b4c5428855221a4bc4075446380a21f2442487c30f82160c47a87ab150e06041d18843089e0c54512841f058e072c2c585631dfe4b9a0c1c9f308ee2a2473986010bb6170c0c185e1213215f21d6c47715121eec3e087c313e639cc30081dd075a42642e1894b00b620d448184b30bc10ae61fe863316921fb4542420f88ee2a24438820f039a27cc15c884107820fa490f8a3a857311dc544820f039a27cc1be81ab0c8e1b9c73986010bb60ec478a810a841f21c4028820f1dbe0fa440d8841150633d43d48a8721be491c2c88632841f21c402887c9041e33d41f7830d185e120a107c87108ee2a2402887c90d86210455f86f507d2166c2da8a610ed2083c406884905ea376a0eac27102a507161db8d1903aa1e7a0c4c08b0f3d01460c4913300a239020c4c051151621c40c486c311ba2a340e28a3b1dbe0c5c107837f00da19cc3d08841050224541e08be30d762892107c35f070e0e4c1078a24838b0144545887107d23e14584405189962a3484c87c319b601440c480bb147636843cf87a1053207140e58837078207561dc808b85320a4c0ea80150a7a3e3c04541cb8f8215b449188d10b061b0c3238835039602043488ee88397113c3b085710fae2ddc00a8dd5083e258c49c860f13e5071614c829308ee2a240bf81c9002a289429e8f8f011644aa028c0511516336c0288a8b038a02ec51d81cb05710eb60c181dc85730b2422787ab150e1e7c3d085850ac60a4c82890c900de005409d8219223628920e5c189012e1e7c3d085850ac60a4c00a90c9162e01ba0e2c051151621ac3c184371475014643888dd00a2289418a84771512062454682b913e607145fb88710dd2120a0e2c59b00a2072c438830d19ea21042cd805103960c2c5a7846f03890ae62cd8051039628944388189039a0e4c1bf84810ac60fa451d879f1c922a1a0e5c47710e2062476f83e910360ae48be405190e2166c0c483ad041a2a3476f83e91036014454182b90f52120c54381cb21be01ba1d6c3ad10e206241c3837f0b6a012c231885d038a2a32231c38706fe01b418582351036373413a437f90e22d3c1bf847f039622f20e2c477151221c42cd81890b6216d42b1801514c207143b4879f090a3aac3cb43ad90e206241c481cd179212041bf86a507d216c45468a3b00ca0c2c00a8ee714e1062623b8a8903120b241b3837b06fa2a2c5128a0d13e621c4217843108c60eb42d88abe88c721c433a8cf50ce60fbc2f343ad839a0eb437a41898c2a2a340c48a8b07fa1b0c05d8a3b1092109c3ec8a25062a3ef44d541898312185454683fd08c62d24542887100a23a445438aff19ea3e143cf8a3b1dbe15343a389bd04722892231c87107fa2d3c23186730c21062630a8a8d07fa11dc54486170862289418a86331476186c1e083351a0a3ef47768b7718fe055425381888c3721c40288b490b72186c5424633885218ca331c7a91c8d186e18a8347042a1cfc28787468c2f1614748879f150d185643588dc85732a0c17a8477151223dc40687bb1d562a2c42087a1057233d2308cb7d0de916565b18c331ea6114a0dfc0f7037d0d36435834d128623743fa8014841f28ec23b8a89041e0c747f445678b6a2f821ddc04d1c0d0eb6340894d151a211c42583fd0fa2311454242c988ee2a241be89f306ce28941bb8a4f06be29c482c818083b700147ac4181817628ea0b1c4090ec102ce4a6887c815f40f43a8403b90c639f421b87fd10b61fdc4a64001889e0e8c05d8a8b015e0ff461b8a8d000243745384001862e0f0c1d1844f015e0ffc5128401080611dc5448377066a3014540800108aa0c0c1808a0d14e202cc01d85ab10c2298433d859481672a0423b8a890c06060201dc6db06d6058c1e883ac80032a0418b83c30746113c0578c37151a0ffc512803b07fa11dc544837708be000434086cd0d921b3c42f87c91ff100ee23b8a890ed6159c506400181762a2c40d80af07fe2894200840308ee2a241bb831707860cd4602844f150600ec7b981f90402076c0ad86410f7a1c4c45888150f524a8c059800083b72a04227847715121d2c0ed8181830229820edcf250775060654084771512)) (q (ReplayFast.packedGroup 6 0x3464045808f12b61e7a2e7c13f150a0e1c16685cf1505016609f8a8500561a041c28dbd00b2174e09f8a8508ee2a241b3837b06fa289450689f3047203d48a6910f0be5173e09f8a850afa44c2018c9490061016609f8a850d02161401583851b7a2a0454686890d16016454385b99c8e11dc544813f150a00ac54086fd0b72173c5068a25062a3fa440a8761113a07e4013908b1ce6130453045cf88ee2a2409f8a8500562a0437e85b9141a042489c8a3b14c2399428b8dd88b731bf40ff87651c7e1c647448bf10f6a43bc4cb438590ca3e545ca8c1880b31a0409f8a85005601642e78dbc80b31a0409f8a850056173c54685b9070a289451d857d00b1173e4328c5a8b7304fc542868100562a0454682b9147601645708b15137a1f2410a84c709c237945308c9f150516160158a8108ee17e4544457d84722d8c2188c44870b04fc542802b150236ec340847715120ae45128109070a416c50689f306f6206c0478e731506037c0858c41187e1b2413042b987d204fc542847715120c541b38181057213a4273822685730d9c2f980df183608543a38d17061d089e68c83b9076e051414c89c883030ff43198bc516c504fe23b8a8900562a040c08a8b057217e409f83fd085a109c3198a8d144a15c418a8367068e08941138c770d16251c877888b216a391a09fc181151629c423b8a8900562a0415c83a30e4a113c3a9813f150e1c0c3e58b670afa2a3461a903903fa1a2c16b89a3062a251c40a457d90ca21645738adb05d6404a09fc181151629c40148a8d19262a34723868100562a0423b8a890bf205ac6568a61098e17ac2f9861301be27cc739837d02161b2409f454d87d221942168ae710b22f340d08b0286931cb43998705099d0ae62a68a83057212bc0158a8108ee2a2430186fb0e9a28ec595820103f20d244488893113622642ec43498e9a1bec59581ff095e0d24020837d1be60f4e605851686931d3437d8b2b03f2080425786030a0a14042ad84c912de2d5c32e85170bb905ae25786030df61d342d5908b03fe08040fc816b0a0a155444c9158857328ec18b854d15061bec1e9802b150215f4543854d15061bec51d8181151600a454683491bb100a643282b9188630a4014434999263a5480381fd069232b22bec78f226615360c08e408a4319fc493434993c6468a0c0c349030113be16b89a289af197c237c87f0db50ec64868172870b00ac54084771512181c55d905b13e50d263e08477151200ac54087530f8620cc2c083490bf20ec450690990ada160c1c2846f1e6a226a1d8c477151200ac54088330b020d242fc90990ea61f043e187bb0b0615b40c18393070a11bc1d8889b20b23484512446f902a176c383870516ad0e163e985208693098441b42e188362e4215cc86517a50a0e7cc905505322b6a0eecd1925e20684054c16d003501d603a84e514e101d603a8a3b0152322c0e9c001149d02a65458075147602a4219916719b502a60158a8b149e16045b24075805611dc170843d03d641543fa801500ea31d41ae819d173211c441d887c80eb415411c8a0d05c21fd400a843d22ce08fc665819d06ae0d7c0e98737042a2a1c3e487a9150601d45278c8b15a501d623b8a890ed600ac5408f9f187a1db42cd803d09de2982015c477151200ac52780a914e2000451d828303ba01d482a843d0e7644b460040758056293c0008a3b050602a40ee82e114e20ae44f9860f00e907760158a4f000228ec1418a710152077451282b913e6183c1a48a8b0f562a1c1c2885f191232fa1c2c1dd144a00ac527847715120ddc0548a71000228ec14182b913e6183c1a48a8b0e1a033c4ee83d9062a2a141fe8f1913760e1441b43498fe243747ff849b07fa2c8491990268573289418a8477151200ac527800114760a0c53880a910da2a2c3f880ea83bb0a0c23b8a890056293c0008a3b14e202a421e803b15160f647ac89f31ce6252c0ee428385060ae45424283850629c40548f46857329c4141860b151a11bc05487d1196611dc54480a914e20ae45128283151a2e1c7ac89f30c0220441a48b4885070a0c0158a4f08ee2a24530853d09ad0a0e23b8a890056293c1bb828317d914f62fe837700aa0f5c73180d70676204c18c831b0bba176c25784a302be1de422f88c90606080a27bc7d110220c6418d89410b7e1caa26bca8b08ee2a243618a611c8e129e3df84ca869311dc544802b149e0ddc53880df01ea27cc7398fa70ff10ae65468477151200ac5278377067a03b418a840b1cc60d2406f84a705722a12253ca8b14e202a47a384a714c1132e2578517193a158433344a788ee2a2453880a9103617b4541860f095e145c6f989f288df29c4054847715121d4c3b484f71509118e7c28cf4875b206c3de8a8285d30ff485742e5a6c6177216fc7b50f6615b2164c8a3204d0ae638f8b48849b07fc59f40a9815229c2107ce1703972d741df40a9841e28940158a4f0d422a3400281cb01521a040008a3b1fce2a1c42387db150a496412083da841f00ac52786a1213e2a320e5c0a90d0200ac527820f05d2072c546824d144a41d43d08eaa8397083c21f802b0396293a126c02b149e10e470e8a3a841f0ff4340894d10962a32054ce5101522a320e5c001147501461ec8ed7062a0932015c1cb151a0144728802a8397) (ReplayFast.packedGroup 6 0x24c05881010712047408b887d049a05ec587801b173102c6012843d047a31d400080f513fe0e844358e2f152d024e0118ab3004a10f411e8c750e06037c0eb8001071a0e1c4ff8a5b0b8218043cd87af182e2cdc18d80b0803f10f4012809301220af40d2819d041e03c407e90550b12272c1dc81ed003e08f463a84650936257c1d091630eea09e4275850b0e450e8601183a0857b10f41ae848b20aa0af40d08ccc8917126c05e8a7c88ef008c40e418983121e8222ec02306ba09145a3887c889b160463740b38046253c0599166888b3f9c00a443fa48e01ba1fdc685075b1924630436397ae12121b0c5d307090a8e21982a310b60d0c1aa82ef15b50d0e42b86dd15b5008e40b802285c7009400042db92c2294a15dc4e508890ae6800845d16ee054446341ed83da0aea136c26d05c50a263248a50849b165c2c586f082f705ec1fd423d83de072c69441e18362103c22c41d392f60d8422f920f07aa0dca075d16b148902de11e8ab4816314cc29889b4813736b43d287a115ca164470b405986ee3fb2015c1ff18820ccc0b086408003000404d8a8a800311dc5448059149e0ddc0e9800100562a046a980b1150a07f40e8876111b2391c37d80eb0f1e02dc0f0831903f207a485a828883c3000423b8a8900b2293c05b802b1502354c0588a8503a2391c37d8cf10e9a07f43b08585113a205418d87e309160b9205bc0b1150a00046498477151202c45428e470e9a0164527837717e200ac5408001108636f423b8a8901622a14723874d0df601645278d5303a207f43a888d50ec21d3c1bb81e1049a0944424856d0e52223411492eb062a409c1a180b71045093610a8059149e11dc0158a81000202c454281d103fa354c1fe871f08162b0c1ae83550496411a0f0c74d0df60ddc85a908504020c6c42287190fc6122c5d1411f845207840058534816329c402c800101621c7c1fe84771512293c1bb811f13e603d4857835d141a085440d824d1505047e0008059149e02c4205840d0b0a00ac5408d5303722e343b08751116a317c08f8e7f01d109a61eb8c17215603a208fcc5f113203a41ea90aa816300040e98a3b109629c434080b1144a03144f98059149e00ac540847704cd031607a8e0f0be6139c8928dfd06ba33fc08f80c5028a394a133c10518be037c04740b188ee00040158059149e212c3408a71204e037c047800108ee2a2402c8a4f06ee00ac540831509fe32e44248b7704a2354c0828823000e222a04cc0b10131074e02c81d283372ddc18e825b000e208a0c1c80f1fb501d626e801480032a340008a85030611dc5448059149e00ac5408075144a0c5438788f706ee398c3df8bf10336088644d864083372fc42fc88151b9226c437f8e9f0441060e541809b1c81000604d8a8b0cc6026c5468059149e11dc544802b1502000451d83770ea6060c0cd83fd087e110421e825108ae116484289c9144a0bec40381b10ae23484445419b830611dc5448753150e2a2c13382690f9232fc0cd8811062a1cb4512821508b629c20cdc059149e11dc544800114762a2c862855306ee0ccc15a8e630ada24cc37d81f9033509a642f8a8714e20164527800114763f9c56d426780b2293c00082671475060e02c8a4f150e2a2c0008a3b0782060c133cd1907720edc091808b03bb32fc3cf418380b2293c1eb83d508ee2a241bb8a8b000228ec1fe843d144a0c5476b9027072e08940c185610ada24cc37d819b913620520c1c43f088227242b8843d144a00ac5408059149e0eb42c18761032206c4606880b0dad04fe18d8798813720cc01580590136293a02cc0591516336c09f8a850336016454580bb1476089c02c8a8b0f8204fc542802b03ba36f45408a8d0d160164545847715121f0c5b68d5b017628ec2c1876119922894084905b141a1dac6f587bb0d8e060a0eec059005616145408a8d03ba160413141dd805601645458585151a3ba43e18a811ab6077443085830cbe1b4a113c42d22cd07760158a81151a2db41b1419b83ba066c54686b514e1077601588430d6e01640ee819b02fe1a0423b8a8b027e2a145448a811ab61f0c4238ee916da1f243b082d50b06298432f8c6e83370774015819b0d7a165c09f8a850ae2025402c8a8d0d0211dc5458a891502431c530874b18de212c423815f030a197c16d8b7e833704fc542819b0d0211dc015805915162a245408adb0fee077416a8c4714c10776541805912b9066e0158059151604fc54286b715922f341fa8075017628ec216844d0b260164545813f150a45840ee8cda80b304fc542802b057229c42e98059012a365202cc81b150604fc54282b914e2174c01587a9150e175c09f8a8500b20ae453885d3151a179c76f4059827e2a1415c8a710ba62a3402c8477151218443e48eab0afa289418a83671b2628ec1f481811a32099c049819b04d2089a133c13f150a00ac540847715121af488080a70a2646f45308bef04ce34b43a5461194e204fc54282b90ba62a3402c88468bcf0fa46b4426989ce1d1c66f82692539175e4ca86bc8ba73e5456d45cf87fa31122dcc861135e1b6215cca71027e2a141c28a8d0b0a016423b8a890ba6173c5128d9314760ae4543884703921f842dc45cf805604fc5428477070a016454685cf1d1e28ec82d8985084e40441f48c35150e))) (q (q (ReplayFast.packedGroup 6 0x267c2ef47f1818a03d492c879a8fcb05241dc47e181aa0dd47318c63004e15b438bc7170fbf226c2ee47dd811e037c62f47db8ec2227440a47b3857a17aa3cdc6ad0d5200520dbc1b70f2738bc14741b79d662bbc18941b1836e06c41b9478d89ca1ea4107430790c60c1a3c5c38f01651b463f58863210d1a5606f80f3069643a45e345598ab206c436886cf0ec218ac46d86948f0b1e1440a4789899e241c48787e304461b7a3c2c5c105c51e0e38187dd16851dfe7e582e28eef194c2e08ca0886b19d4435843506161dc61af8fd525051dbe1be839d017627fa3b3c7ab0d49051e11f81468ecb156c406475f8de2005227bc75509ed02e640980b88eb3139c56746b790223a7a359c4270eb106266d081888cfb2594359403b887a00ea312c6250cf919e631286788037189400d414f8c4a053a33bc6250ced190e31286b68003190c000463f8c7e000206dc0db000115162a280008ce319c400046378c6e000209ec13d0001050e0a1800082930524000466f8cde0002356c6ad00011a7634e80008d331a6400046978d2e0002336c66d000119ae33580008cd319a400045498a920002354c6a90001152e2a580008a87150c000407f8ca601fa27cc4f91ac5148e291833488e30d9c65c427f88e209fa3acc389180d1cde1d1927e8e630e24629472f96d211720abc1570125094e3b78252834f01b455c4199834e0662394c86b17f11ace5d78d5c8a3b1e0428e442f885e386a08ec6b30239086621882188e3f1dec6d7471385de31b2105c78104151c369b3845c8de3182c7a5408b8536022a019c03305cd0836431820c8ddb393c24546e9a27614ca373cd4b05cd1b863ef80ea873b0e7407546dda5520c4a330d249041d18f64ce80ea8c77479405b45e3a4aa03aa2cfd265016d0fe65fa853486b312dc7bd42bf8b26370c1be89ed00aa1afc52640559b86164c1af837706fa27b402a8a55168a29320ddc047057d0486637874b0cc2197c3e18ee920ca220202ac37714a21b7452586030eb21c941be89ed1b86092c2c985ab149a03d409086810be6131c4898c9f18e213f428184ab0082224c44a88f3118a0d6436d81870376015484c87c686b3191c14482358c760002090c59306ee0df44f686dd1496293407a8a510b56180c3ac87251b860d7c3a58c6f0356191c11a84c71226140c01e8c4d0242178c69982890c7a000211ac3770dba292c52886030eb21d2c6e1824b06fa31bc0af83f9030a29344f68593046a0d621fcc5ab0376230c46288950082167c282887f1bda1f541fc46dd86ee0df44f68dc30b2619ec52642bf8ef60afa11acdc30b2608d407a85f3223e312c9328b590001191632280008d9b10ec1ab46c9a35e000215fc23917ce0afc8308d068d7f3d64002823506b11af622e837714b50d6607a838d06b11aee299824d0e8a0c4a35ac7530e591ac605b824d195a083a133cc931551008e01182668d4b008c4e34675804626fa332c0231669198e011896c8893008c224400f8046003a047c023011d188e0118da286df008c1b7462180463dc230dc02311f912f601184bc85db008c176461780461d7a308c02321f1179e01193208baf008c7e345d380464c6a2c9c023239d1646011917e8b17008c9044589804648aa2c2c02323ed16060118f508aa3008c43b45358046285a299c023152914c60118a588a17008c43d44eb80461882272c02315590e7e011839e8917008c5174465804621d222ec02315651136011887c8627008c53542e7804629ea15ec0230c450a3e01189fc849b008c553423d80461e12107c023153d07b6011878c83d7008c56041cb928a3a3a0decd531dd21d3a05cc62b0c5e063405c417b8df614fa0abc023097a19ec284411d89ba055a04ec09d0e79045e3ff88b682032b6c4298d3c817b14bc31540b19626368414c801515b6151c2c681730be502a64a68312804b008c40e801f817a3e6421e80a906ba34a4173829f03da007c012928b168e0402012c0bd173204b421e80a906ba3e64173801f004a000442180b1002a3e2c3fa87b120aa1a044a68cbb0c5902c605e8b99016243aa05ec3c1183e007a058cc0f017a2c4a054c43d004a02a40e583b68153008c012843d015202c4175907105ce045c1dc84650782415400f887d0d421e4c41b41178046009421e80a901620bac82a8095003e000495f885500d6154408b8ac90bd203d424f8cbb097a1284793411781520094096843d01620bac83890550d02007c00088430d4221ac83b87b101e218b470581bd1c0102c6665829f00d22152054c43d004a02a414a80b0815345d405440b181622534189801f020300943d58ed3244502c600f80b101ea00943d58ca281e3008c78d40b1a196007a049c0231579007e21e8025003e024c82a80b101520a5456d8a7c8163008c21e80b106ba08545598aaf01e239841208a1915521d6c57a40f18046024c82a894d152e007c21e80b10d0241c4559802508ba431c2268a6c8163024c82a8a7d00462acc01280010d4203d454b89ff01aa00ba049c01f087a024c05880f11706332a078c02510aa01a40b68cf71f3102c601187c9156610f41ae821513b21fd45b48aa88127007c21e8025015207bc049835c81530edc05483be8127008c012843d047a31d400f90e915521f245578281051e0bac00a859703d6) (ReplayFast.packedGroup 6 0x71213fc39514460246307893c803b122c94185930122007433a8fe104fb21c499a830d1611024624580910c76007400486dd0cc20df433a824b0b260d7c513827d045f0ff4117427d8916002436e8a270b56180c048863b0cc21d8c1be867504962eac425868b095e141442480410fb2207a117c5ab0c061d8c227814118de1d2c0d5815f030a11f417a880d0f7e1ef43ec85b882831a2c3448845101a0ac47fa81410609024600486dd0cc20b8c0488053144d02462c9822f14622194245801d0cc24a0c33a834d266a0c3467a8090845f1984419915480f31a14326807883f3150c11a401d803a002436e848b0cc21d8c1be86750496164c11e872503f2289c30185ab22aa0fa46728a1d0dce0d8431d8b6d200e3bb43a787511122242402085050a06123c26a41f9803a002411e859303f22d3c1f78c5d069a18ec1178a2284bb1a046cd422f8b2621c42459283039a002433a860f04da330c37985b1002a1a041858c770ee107e68aa8660803b198400e8fe11456002436e848b0b26024462e81f8812328ac00486dd09161b9c04881f982d6289a048c59310e2122c9418593039a183c01686f31fc618ea00ec66109164a0c2c981f9003a0734048401d83f2198400e8091944e002436e848b0c0600f43b18b4c803b198424586750b2600741858091045e1dc2048c091012a130a117c22f0b2500763308593003a08be438915483f30f0433086750b260d7c1d3827f04ba0bd4186847322aa0fa467281f903ae08cc13d81f300121b742458763094a0ce406b80cf13c907e62c98661091645541f480090dba1d8c14e801d144e16ac8a88cc510190076245800925060074373412982522214379401d800a183c4e9400989164a0c33a8009045e28aa004c1f909164a0c00e8a27001218ec2c987d1065e198468d86e7250619d4023859306be184c0ca827d02ee0f220cac0f30382361c0ca86ad03510cbe51384f309161c3c37d8fe107d23394161c7d10ea61cac40a8c930b8617142bf868b0f1107e62459283003a289c004863b0cea011c2c982c3035607040e386e70982184c51587530fa209f433086fb03f2128439584c70ad214920fcc48b250619d437384c1145600745138593058607040e380090c761f4413e86610df61d4c2fc88750e32197419781f90fbe19022b4d2830c26166c2fc8bb10bd509f63a992830c2619d4023859306be1e0428e8f7b0a52131c00a830b177609f2161ca230586122c9418675008e164c1af86130a5731f46bd4035982600d2124c6131af603cc02382c504920054186852909ba01bc2b4852a8587122c9418675058608bc004848b2506007451386750c761984023835f14563f8441f8cad0ce2131c51183f78c2604ac699800107ee329429242c389164a0c2c98675001218ec023835f0f020b141618a2b04921d4c3e882f5101a166c37386131af614ac07980748a1f206c51842c389164a0c33a822f89821b9a0d1c5490f3d021605d8a1c8013122c941801d144e17e42459283003a289c17181a31462164c04281c70cea13cc3dd8661041601bc2a985c10c9a1eec3e190990bb2016c0048903017612cc2ed800b11e1068e2459283010a06ac00e8a271036198437682e30916164c2fc86490daa1a0443a838514550216245801d144e0b8c04280c7005d02863dd8660810b19d41af8d6d0c261b9a00ec48b003a16cc0428675008e164c30c8bcf039a0d7c05086e701e6005418581a2814319d402385930c322f3c245801d0b660d7c0e680850b6a0dfc050801501e6288a050c047012208bc82f8fe1014205ca00ed283010a19d402385930c322f3c0e6835f05860074048830b045e417c242817310e23f84050c4d906b100760238619179e073400e81a5000a417a00ec619008e0734095801d1ae205e46108619039a011c260823309b6028482f42c38c32011c0e6812b03460c341368fe10f02331c295827b0a5a01bc103849901b109b64388cf50df1068e13e84850f0221c47f040858c320d7c33a80470b2607340958bcf0346417c28782c30a56149400e87810d3e00147f08085061621c48b6826c858719d42c9835f0b6a16cc00a830b010a09b613e82750f020b0c7f0887104d9007630c80471ae214ac29281790f0200745ed450f8cea011c30c835f0b2607345e781a320be136426e85e902e60054042830b124209f4103850f1fc221c437b48758df64a0c37386130cea011c279835f0bf21efc73f887510f21b6c2cd85770b5221ec06b832f00b61c64402890f0952133c5d1487b8bb617842e084a105c6149471b863a90f317e4941835f0356061c09580c70bb6170c2e082e30c763a0443bc789195921d62fc86d5035604ac06385db0b82324c4274873828600023abc7570ea614d2434c37b07f1219e05d8a4290b728c40128a4690af18cc1dc48558cd608d2429c647200619aa008d2e1002120c62f9835d04820012416cc9901d520a606d863e904f3d6430d466d8cd219b4037401180220052412c1490d3a18fa3f2c7e500291e36384878c904705140d4481d88361d3a1b2c365051d206622e80bb01d5127624e8e82902f1a0431f480f906642f23c6c70b16ad1c4e3c680f121790d0e4328c8b08660d0c389914c901740c42984461847211821d8ce0f0bda2bb41d847ff8d02023a3f9c65d01ae)) (q (ReplayFast.packedGroup 6 0xd9c04e80a10a660d9c16280f90c1e0b9a07cc2c50b260734438867504fa31745a783e907de0fc41af86f304da158c2d88875250a41cc00a8c13034a0492050c0a10c760d9c07c809d10660c4c1fd813d033e164c33a836706260fec338866f00de0c345a782c506be068c23e80eb098a0a3400a81c11072121a262c0090f421f24570447d8526491c3198637159504f61b386c301f2028431d809d058a002433a859306be11f425c81a3027a16f4420881b169e150c00082350ade06848e0447d813a0d9c419819fa1c21a9209ec4b901d6105441d81a3027a0c2c3f78bff24ea4a1423e8543038e01ba09ec015038204f45be863e827b068409e819f046a2d8426244b987d20bd636e80970fda18cc3f240f9814218ec04e883306ce0c4c2c9835f049a03e44388533097203ac1f48677217e1ea427282e71b5a0bd4324879b046a18fc2a4880103110bd62fb85ab0fa21d1417a8c610db61a0434281ab046a11f435dc5490c6519de2d587d10eaa19d41258593089e191c6308141109115a632e865907c6183447744b986ce093471d8008867f19642af85e081f30d9c12680a10c760274004859301f20fa413b40f9814218ec1b3824d001203e413bce3b01d503e61b383130b2619d4162809d04fa14cc4208647014218ec12687d110660d7c40d90bf047a1ea42fb84e501f218cc57e8297130209dc17a86ba81f30c4c29985ab1abe1202050c2e306ce027405085330c920c4c2fb85c1106630e485f40a18b260d9c162867504fa317401682e6813b0d9c22e80a1067e15a42c9836708ba0b1433a809d0ece0a8407c41458cee0b8a07cc2e702ee10b47c482e315ce217c8788cbf0b7a070407980f9027601bc6328ccf028a12e433bc6770add02762c9833f0ad210b41b3867504fe1dd438987eb0296459c56d809c8ad30d9c40c433f86ce117416286750c7615a419f87c913861f44126820701411c8e307809704a91b8e3078254840f1dd43cf86e30e46081c1c787df01390cfe2b4863b06ce0b1400486750b260d7c19f884908ba194c20a884f01d513d666488471152212219fc56906ce11741898763014220241b3863b10ba0024162867510ea1fdc27a833f109113d62e084f50e651fde12687750fed21d61b3871290bb0d9c22e8bfb01d60b142c9867506be213e3c387128ec70d9c004845d0c760b142c98569062619d41af87630e921d5430b87f70e2508ce103823304ed1fde126845d17f603ac40f87f7108d207e103823326b51f7e30780050fbd1fde34082e70c1e1f7e04893308ec72fec075824b089e1c4c3c38cc9108e1a3c346876285430c341f2829305411e1e0e683a70c6603641f28b6081b3073433687710a86432406c806e8ee34a1400a869d04690e9e2a49247074d1d8e3e1808324a11b5e04086908ad318ec1b38009058a164c29985690dae1a2c344876319921d823b1c36708ba14cc3e087c31ab6160a37cc0970dba1fb43198015038203cc0a481a88dbb025c6d0879f0a92152c2a18633002a43241ca46d7862614cc2d5845d0cb61b5a2f4c7d915f115ee6648d5515f2211a2b4c53308ba356c299845d020a113c2b4868b0f821f0c4d745698a660414227850f9992355442387d710fd068e3f681a28a0b01e436d86d90c8e1a0411a44db898a1e7a05fc1cd0c3202fa1b3c3670011135e3cf8f85098b150c0374255800a0952261cc350d4910861f48420894b15ec136442190e219ac4204365838a00d21acc41b083a2202162c00925060d920bec69f0f0d05de8e38ada825717a431f40d9828626940be80d90a96000205fc0471ada35ec26280bf09b60d6201ac613008e1084242812b002a00d40bb82c4890b03cc210c6131af509fe3fb8964838b011c3c085b30c3235b46da8d48803b1dd42748b728013007400486dd09160df42c9844f038a09fc51384210c76143c21ac48b175616ac301829d1ab61f0c424868b0fb2135c44044218916002436e827f144e16ac301837d0b26113c1718421146219341ee8d5b0f861b6c34387c1135d09fe24592830b26073400486dd0ed200741af84a5146610d440d8a31129a21ac05d8a1d085a1204242885d05ea09fc3e49360894b0714004848b003a4a0c33a8e911092212c35287c90fa21a045158775094a130a26ac1430c7d130e04e879e894b1dd43078cdf1bca08cc9984421903600720e2c01d1036002436e848b0ed20df433a824b0b26113c51881c5144e16ac05d8d5b0f860a740c9814108422e0447a429d8916180c1ee8121109d07162458a3107fa4a0c2c9844f0cea0d7c0e681c50176287414e848116c211f4435830b0c761eac4238ee90d4a1f243eb89a302fe00543bb83a78cda0ce62a4832f8d3208d214eca310b260f048648fb11f960b8c2a18c670c7507160c9848b2506164c0e68a3107fa113c1af80bb0f8628740e28a3308420b8c43588f51cce12042c185532191071651887c30176064c33a824b0b26113c0e28ff5060a107c46888e2838b211451880bb143a064c340848b2506164c0e683fd00121b743b4844f06be20347d885a113460b1c16b81c508fa0f0486488370c8e3f2c0fc41c58b3628c405d8a1d09164a0c2c981cd00121b743b4801d0cea09fc0e28a2b0e66131c373860f0bd507163ba81c484ff0f0423a8e56838b346413f80150fda) (ReplayFast.packedGroup 6 0x17a43ec87d70f9228a40b28a3f078a066c6e5847a82cb3e142728dcb218614f427f858281a7034c832830d16f5034e3ec87d70e9e17a43e887c90c2e0ddc069822d07020f140b281b30d7e28221e2c6c3135508b619e875111aa22543a786c30a4228dc4d585c10e3608b40ad861b0c021afc0218c3d1411056e2e084b1078e0f1422c865502b6176a069c74f01a61114425868102ca299c06281b282cb17042fe84af0a31034e3a786c30a42299c22285c110961a04062861b13de12c40bc864102ca034a258c5c109623d7a1bbc7d70fb21d4446a874f0fa21f24361858d06ee148451b8a6714420c744d585c10a0d163600487d70fb21d4446a874f0fa21f24361852114ce28847c284e50b820c5428345218bfa12bc290418d831a29d22b2ce09046914ae54d8d4d0e8e0ef611c81ec831b08143e4852b077a28e470e818d18910c86511836d06423ef21dec15102fe3e1426184db0d320fb40a1801505320ef2295c2650fb21f5c3618a5f095e1d3c290c9ab0a3b170428cd1db0c8111167c284c30d3a1a642224507868e20546ba8b6f049607b2272c697098513167c284c30d3a1a643be44c38cd621542a1854b218a01bc41481431349121e4238b8b0afe313a242c17f02a21a5c33584570c7e02c42a18143002a49d4037447b878e05e223ad1db15ed11863ba8baf00720bc423044738b821a34441865501a50816102871288af1a5c42a4205840a3b141028a6914ae2ac436188330a7a1efc2538dcb02a22b5c2c189410ec1081640d820488ab16b47cf4205a22208147528dcb260630d43468456840b3ecc4198ea50d2e1f3430b86c30bfa1ea498187ad0f5e30d4748830d0a7a08145e184570ada199c0c98f59171622ac73f89f7101a03a406a84550215115e61a8e910326115a236d08b002d115e4a0853d0f5e0dca102ca53153a2a8c1028a2887ef16348b043f194824aec6248e1d025a205a064c0c901c2042a09fc319027d04c6098911487cf100477543b183be144400687e3060624d44d387650f8d0e366f38a9286cf1484349435b82860ee20b0c16106650cbe1ae8239074106b60d68a5083770e340dd430d86ee0afa162c31522a10a5e43f89af1aae0ac20d6ca99080a28f20bcc45708b206b40bc428d95ae29fa13dc8470d0a29ca13cca3d1b32326213ace1d1ce2211a105c545065d08162058e90838f2d6453941c5847a0a5c13c41b393de0e0c52541a78df61f4c5a141958782431422b84590aa605e60d9897a82c70c5c19a83cd0c82401c7768b6d0e9d04f634387608257101c0b141298eba1efc3de82e30b8217748ed856d019e259c2e6412581de1772089c7a909c903e67488a788163152411a409d8ee613844ab40358a861e92004c367058a19d42c9835f013a002422e8035016e00b429986e700d63b640758713197e1e84058879e80d70704242402d85c6011c0e6861910d635b4016812920be05e431286a70b6a3c32016c619039a35b4035802c806b0d9c01a871280d705e40d2403586ce002422e82c50cea0274023859306be01ac34080350c8e196c32985330f0e073430c850720fe18fa01ac367001216440358009013a0d9c16286750b2604f43c0820b08ba210c023835f049a1f445fd80eb10920ff401a853308ca0b9c342861301f2071c28e806f0a52150c97340f989020f9c0d240358f02082c02381cd0c32331c03781c5006a0b9a035c367013a0b1433a86e7098201aa04ac5c112e238a2035cc93049900261628675013a0d9c00483150b260d7c050806b169e03e433080951082219443a82e7098209346868613008e044c0e383c91af60fdc699812a8227184c260804700de06941868249266e044c3d281270a9605ca04ac06b0b2619d4162809d06ce0d7c09280950c75049605082e30cf2071c0bc8d6d0c260b9a04ac0f90cc2164c03583670cea0b1404e804700120c541af81250ce201bc18686e70982184c12481a7040a025434083b0812b19d4035867100de164c1af82c5013a011c18680f90dce13041248613032a164c42183670986188c04a8afd0029067e57e847c812b19c4037809508f904962e08ba7027a093207cc367101d01ae1628367013a19d409e81250b2603e4432863b06ce19d4162809d014214cc03586810d0a08d42a1871280d70d9c2c980f910ca18ec1628675013a00241af819f0f020b9c0358047034a11b423d82492022364c0754249852e4d72089c1130bde131c35841a58c26011c295419f86ce164c07c806d00d619d4162809d008e0d7c40d90a108ea11ec12482e6824b20e407cc3670cea0b1404e813d01f219bc2e08367049a20cc0048315174e42fa07cc59310820fa4036806b0cea0b1404e804706be04942b280f910ea23fc3d29073052e304c13d82750a3211cc6b640f986ce19d4162804706be1dec07c8712824b0d9c33a82c5013a049409ec4c105cd0496092856f06ce164c33a82c5013a028412687130a5e14cc2a185c10c9218ac34282e7005202da092c5930cea0b1404e80a1194a16bc09281c1002a4a1443a4125813a164c33a82c5014232941b3806d06be0494389884107d201b4035804711fe1e94839829718260d6c13d41258b2619d4162809d0142329442083e9008e0d7c3bd887501f323fc3d2891504f50286438827d18ba2f842da8b4e813b))))) (q (q (q (ReplayFast.packedGroup 6 0x44420d3c1cf0669065627082d9030f00147a3412f825e1ea4521924b04ea40e43408f46825f294c0f88c99147d002e8888099228213cc361812f232e07ac901871325de002c54e8aa5195a40bc2638a2d02363f3c4fd411b8f7a1efc30085550fc2204c62a400b8f522f0c42388490236250454d840f04961cb413881530ea22b0c2e08b37001604fa097c60b09e61b0c27080dd0cc61c4c9778dc302362a7450a87bf0f7a0c0c0ff8b3f04be085401e87470f923e7c2cd852509421c6482787010dfe2d5a08dc7cd0f521eb47488941231e103c4068b8b13b50376270860b1e8e32343bd86a3000a24f42f782d9257e03ec175902d077d026640d8099016e0c4c29882050c2e083c08d812f07fa175c2078405081a03ac86f84e501ba09343e885c1174e0c6418d85bf174504be04c80b7025e2d2412641798cd6115c27286970c7e02c42a583eb0526052400a80db076e0bc4930412f8236026410782ed0a6208140bc80eb030e161409785f50c3605f41e1831704aa1fbc75c41878cd61a5c0ca412f8d86170409786bf1e920a3a0bcc2050236026410782ed0a621b0c0bc80dd025e17d430d817d0e4503760c384c3012e36840c480050772031486283ed01ba150412b41878872179c3f684e90b2904be2e080b70916002418a8bbf0bb21efc3de868f0d1a19543f0897b12820ae2057cb771282054405790a28237026417340d38cd604ba04cc81b023602643d180d3006e2a8c53785fd0d86061c11d85c11cf2476c0108641019e259c5944187949229742008403006e2a8c53785fd0f62476c0d981868133034c08d8a49006e2a8c53785fd14ba08143c786c3034e0264519823b0b82476c01093430786301432082fb159a0ea204cc5fd06da0c7413485c11cf2476c40a8099180509a61b68ad501be33b418e85fd0cd61a5c31f85f30bda04b4263860f07560ebc62784ad14020f1c16885a101c61d8211dca4914ba1a5c7ac8021078646620d3ca49006e2a8c53785fd14ba1ec48ed818709624d0c098828d12f5061e5518a6f1066129a08dc0d3006e2a8c5378a5d040a046c0d38725030e0ff453f81790b8208ec26187a11be60a640ed8a00847717f48ed8e7914ba28cc1b6840708120c543208df3019e22ac456896701ce422c1a581d903fe08aa0d9c28d15ed061e01b8aa314de061c53f41a7954629bc2fe876915561bec5d18b9f0f7e1ef484584c90a7a15b40ec889b16ae39e20c3c5fd02f2170473c91db030e19046f980cf12ce280484586bf1f45061e2fe91db1cf22974519836d0132409c18a86411be622ac4b380e721160cc41c541798d2e06ca097c3770989046e01b8aa314de29742bc811b07fa29fc3df87bd1672131c29e8583025628cc7e790df140213942e08df2823729bc55180370f9217f452e84450b8239e48ed859f0c82033c4b38807190e422a069c20501a6292c40d85fd14a612bc08d812f0f4628d47768419034e211c0c38a4d02f228d20d3c4af0bfa1f5c52681790962170411d87bf110505e625786c310661a5c7ac89ed057e270473283cb099504be529811b07fa12bc1d1812f067a437c0d38847090e1a040c989a3149a0b5c2728ba10b8229546f98178834f1f2473a84450f42170414c8a4d1be600140bcc0c513d904be08d84af0bfa1da450f841b083a04bc4238179030f17041c141798d021b0c0a981b3034e4bd2097ca1f083a106c3e487d70e9e3e142428a4c823712bc2fe884916ee212c3ec812f146a05e408d884b0d02293436189ab1eb206440c389ed057e325a0bcc84b16ee12bc2fe8a1f063a05e425885c10d1e40648ed874f0c520aa42b64179943e1b0c0e489aa825f212c34088490fb239d45bb84af0bfa06cc08dc5c10d1e11d2069c81b01a61014102826901120a6c30b840b07fa046c30d85fd14ca288435f80f51412370c1ae830303fe396208dc3fd081e1034205829b0c2e046c86f84e5108e04bc3468a650ea21d3c22c830d0952190409f8e62825f437c27286170d8620cc19784c308f614740bc853d09ee372c56b812f0ada25ec3b083d50ba20cca28ec4af034e11640a9884688f72a6c257853d08b2129a197d0df09ca11ec6e5832f108e2b5c27b853d0d0218747ac83d522f5046e205840d081e1b0c5148a21095e116434b81b3108e4bd40a986fb0235130e3f787ed0022005478883a101fa3002134c0d3080a022410280d307fa103c205829b0f921f443eb840d0e9e19fc45b832f098628847f380051eb2186c13489ee865f36845148a9b0a56139c27480fb00223c4419744c38bfa1034207874f07fa12bc86f84858a3a1392134c2690c810a6e205840d080a103c1fe829b090a28e21bbc7ef0fda0ddc0c6448594be099486f8a7508f712bc22c8b89098511662e088470707476c3468af686ef1a7400a429b84ca1f243e888450bd222ec5118a39088a297c2e0879f0a5e3824318852b026a39e2069c81b01a62122116c91d101906ce335818d1f0a130a0c6c7ef0fda059600a81490c7d034e10287c9031a034c0bc816502a2121434b866b147e06569a3863e82f30e041c1836d142227dc35f8a2882cb17a4102818d01a629943e88a9b0fb21f5c3e481650a56139c2748195147e0f146e583c713ae05e435f89f6832b212c34080c513ee065470b82990536005421d839482cb) (q (ReplayFast.packedGroup 6 0x11243ec87d7023606c62fc87bf0f7a20146c885e90362226436d41ad8e922e6c331411b9036002c2248a51151e0bec4248847035a102c3408a2714e6046c06289f485f71f240058a8f0eba294417d8a73061e0a142848a63100a13f42638747077a1cf2187c75d1d962f9410a8a0f0702423a17dc00b08921f245478a51144e102c53982fb042a1d1c76584c71672298a17dc00b18f504e609c871284f33ad42b686591c9507862fc8a5082cf01541754139903604e4005844925de09e45b68d5312821d8446c816724960b2452141678f9a32648e9413990360e8c005844900aa461c97785f903c2191c73f82fb153a1ebc61a87ad1282354c5b686850cfe06c430e88bf07ae035c09c816683c3002c28592ef089201548c38841078243140f0855305f62a743d78c3512822db434086850362187431f865d01ae04b40b342fba5de0bc62fc82eb8eba1efc4a08d5316da2fc4172c76105b3222c44e90ee85a30a4c04d42c9862e0f0c7908c04857f172c40a42b9913615b214dc31b132e0b92114c13f0b1d08162e086551c31078e3238cf510a6176415284a916ad002e40d800a83670194520415b8d2e3d62097c60b0ee60a6a04cd0af0872076a02bc1330a21002e02b80b70a620264005812f02b6061c12687d1105a083c0c3824d055205e42e08ba70df60c640d9839918d106ce19e8ba1063206560a88f7512822b0a0adc0570916175c05b8099025e212405b85310f921f441268c851d95015e186805681bb281435f89ea815f08144fc40578132002c09782a90c161b0c0578a5d14a6037419e818714aa39d437d8cad17421efc263815b146a3bb4964884904e21a0420c85f102a62bdc07a805713da1804239415b874605e456b8849108e05560c984ee81bb02bc5298a5d0132002c09782a9143e056c5708a3502f22b5c2e08cc91092211c0c987610ea2037452a86fb26122e8206ec90902f213cc39280dd09a6281c0ff815503c5056e0578a5d0132002c09787c91cea06544f08eca82ab3a2444740af8132002c09782a90c1602bc0ad8aa30452061c55581551746131c0d982ab8d2e17aa0d9c6fb0b82008440a415582b60264005812f0452061c5558aa30552182c3e481550cd61a5c22b89d5016217b42a591f4830f061c15581b2845302bc0ad8a4915460264005812f0552182c519831d15aa33b406f821504520ae455586fb1746131c2f88b290d2d0ae65688ecb05571fbc0024229813204bc057815b149228cc676821515aa2a8c30587c91d962aac37d822884d31a5c5c3422981be292418e88150b8205ee34b85ec82b702bc04c800b025e05ec0ad924f10922d243e481871535056e305815b1932211c34081b319621aba0d9c18712b62b420adc9410d861f243e887d7030e290495d81b302a217a40ad8601057227e418182058d7e284a0d9c66b07e105ee3d18d0120822d24340817b147e28a454d88a315a905ee5a48b7712821b0c7a38a4114560c747de89ab0bd2066c300815a815f0264005812f055202bc55181b3155605ec1028ba3098e3f3c134420595562a8c0bc82a902ab1f5437d85c10d8620545f8831b02aa046c50086bf14360c0c29d832b065105ee0578aa3001604bc0d98aab146605ec0bc41558fa617044d3836715ee1f8c32a84a90c5a05542ef41b3815e2a8c04c800b025e138406e8a1b03fe2cfc10a8747061e1f9c13440af801604bc0bc809905521e3c27986c315ae05444a08751112a242410280af03662a6c62b8b4906920ff410a835506ba037c07a89f70742180406a824b203906ce19e894115ae05443a789190ea223543b084f30d8608a442385c105561bec0d98ba085571704340890909a60aaa114cad7128205443a889090ec2236c27987d109a6170415f822900ae1954316862b02aa14dc25485de857f170434082ab83c6223c7448f590e2a37cc4fc40af815e28a48178a9a815f40fc4a08ad702a21d3c48c875111aa02bc424840b25ea1bec5d085c1036502be56b894102a21d4448487610fa221142698a2b062a2fc40f18e63204e428c057888f01c20c92102c00b025e026410281870f9230bc261418789c2371c0c34205825e026410292fb14521a0420582c8840b0264005812f01ba13840bc894102a213cc15587c9040a211a155c9e10e8d0aa6305874903d60a6e2708930851b07fc2ff42758e922e4c0f5426982362802097c12f14fd095e3bd82aa825f0b9c097825704d229320d9c81515ee06cc02b845484d3326451c425784ae29d212fc1e50455095e52690d90f9204bc04c825707020db45058be51445095e51c84050fb21f5c3e486c304ae17a41e2815b0c02066c15c8a2306062f94505425794721014190906517ca147a097c12f05cd08ee29883750b26160411d828e845b1d94116423b837614d2114c7d90fae2bda097ca4d14ea04bc005809909e60c343ae8847109225045f8840f0816081453b899922e209c456181ff07323c02102c7bf0eba1c9406985c115ae1d8436f8751121e134c0f18811111e398c74480cf0b061c5432885de83c7170440a813f0952125c38c8627161906ce0f18228825f002c04c8a750fa229dc3ae87d90fae1f443e480d30b8205442f4808311ae0c347c9812f141607fc744888f18461f8a097c24b17ca08ac8518a22801702640059141025e) (ReplayFast.packedGroup 6 0x154099806100b20b8c1028a8f15362c943248e7f0b8217640f5816f001a06b453a400d8e0a1c1c3f1800d134e240c2af898b096506b61718e2f13ee19242e0833d108620546ec8261147e3cb421e8425215e275a02cc01900aa04cc00582e303d601620d3c205027101662e080588267018400c800b05c604cc547802f01aa27dc53a8bad0e7504ce0058061003204cc02a82e3034e06b452882891982014c5258eb3149906b63f581ad05c6015402cc7bf040a01647c9829b1029069e09982e3040a12c43ae87bf0ada069c3248e2f005e39fc2ec81cf12ce1ea42368a791d6627ea0d3c20502722a4a099c84305761ec2030c01900aa002c1718833026601842fa84bd012614240dc83150b8217e454788150df62a4427086950bdd018602a82e300c217040d38a53151e430c5148a9b0c922c940b783971cfe1d440e9c971072220520d3c5c10962069c5288289143e295401785d9062a1bec0e78dd900b9069e2e081a680c30b8c2e087eb05c6210c02a82050e4a01840e98a510512287c5298e2f005e014c6608e7f0bb20c542588f930eba292c254852316ae1de426082af1306281a0e9c2050f1e069c54790c31452192459288151cfe17640b782c503a609d430b41d38922157c4bd898b03a62034268855903ca079c20382dc858b355c3f441a79f26016440a8315144e19243df89b080c3018453a8a4d00b3204425880591f261bfc5ab8183066d04ce00c800b05c604cc0dc83150b8217e41c68a8e8267002c17180190b8201541028133102a0bf42e081a7151e2a745148649005e38bc5928e0d063e05bc73f87990fc61d44459886f02b1069e2e088150e021bfc1c684b100b22d5c0174133a1860c5437681391459018640a831514450066005801900c239f4389406180160b8c00c85c1041e122c18a80610da22e9c126406180321c4a01dc20107aa181200cc00b003239f401d8bd1062e01848cb878480af26646ec40198032002c18682e31086069c1628ce5059243741fe8b290266294c5148a9b147e2c2c27f8c0500ae3122164c7b113322052099c7010dfe1bec52a8a2b14820f0c1ff813319d90b1643191c7086e25348f18cbe834f002c00c8199a32e0b8c2e08129858a205200cc00b10c60c1c17985bb025217d40d386a119aa006425a844715a206620d3c00b05c617043688a23029b39bc684412980161b441798bd119ca0c1c2dd886305c6170409486a119aa006425a844715a20664307881505fa0f0c0a6826b22f504a600586d105e62f4417185c10252295c87f8a5282530c3453a83c319ca454409481a712a909e61718649041e33a4189413d8d0604f2106cd6907e9018610683070fea0182099c31d07ce26441d58133104109462fc8a8f141e0a3454841bd836218fc338806e837317e451341b78df61d340fe8bf10fb5065645d81358b8204d209cc2df0f6a1bf45f8889b102a0c6c4cb85dd065a462209ac5db026a3d32038c9472611008e6f7819b01be0414047400b80e2002c2248847004601c400585330a6204e422486810d0a326407581b1032a19c426a4195a18a065409c41b18cde07e2038c81b00e10656168806e80e3008c107800b08921f44038824d0a6200242c083750a6a0a3c5d682e680e3002c2248139004614c403881390046002c22487d1049a1f242998531177e122c0ca83fd080a03ac0d8864905ce17040db41b19f0a136c1f6835a832b002c425844880e31f2429982e70d0a21140d880eb07862daa011c81b0046002c224807114a2294c73a8a5502cf211c08dc16b17421bec04dc68b0d122124161834105ae0c5c4d14071804607ac005844900aa01c404d811b1536211c34586890bf2030442481d1031a059a060c0c121dd063632c85a91ff1059e30e897b05620f545ba411b80161124011805505e201c204dc00b0892008c02a80710bf21f441758a9a80e307ac5488e33151e25045f886fb22e22d241388847081e102c0a98af7032a035c29d40239036002c2248071108e002c224811b0046294c0388d1b0272026c02a8a4d0d021a240b38a35036203143f787ed23e2023a0b3c75d1dda059a038c09b067a046c005802314a61d742fc813908921f243eb87d900e201540b38a35036219242258b5882cf401c86683171cca2fc45d6888b040224ea04dc11b0016008c09c844902ce346c6818a35149a06c43f787ed002a1e6c0a4818d0c8a19bc3ce90c50135059e0118a1f0236002c52985f9027211243e48071037201540b341b99b2628d40d88649040a38bc28786d483633e1426d867107da050c31f92390f35059e18a87d90fae1f243ae86810d1621142f4808317e231fc46b889d01be141c5d4808e80e32934011c11b0272002c224802300e20c3c64c8a3f1a36059c0d880970f3506c606287dd13ed059e5e18a2880e3046c53a800b02ce1122011c11b0bf204e4392878f001611243e48071067a015412881b10046387451f81bd04f20c041ea845f03720b6c3d080c505323c2c1d6879a837b1f5c0de40238fb21a0434588450bd2008c46c89f70592031451f41b18fb21f5c0d8425185e229d2038c00b08921f643eb87c9023617e417d830f1452102c1b690c3214613fc12882151d961d1c30b8a65098e16ac27e85031b2212ac038430f8016112408d81678bf2059a17dca750016))) (q (q (ReplayFast.packedGroup 6 0x1c402b81330a7e28ca009c011001601c402b80370a9e15f40c38012806f004402b8071024a00241028aa3096228cc18a85c11f2620540f180f7015e00dc35b8e270ef639fc0ac8a1a815f073c2ee401180ae01c40058011015e2a6c3e888490302153c0bc89f70b8208147ba80d518aa37cc429855d01ee28fc18b851b1105060654d8c930fa2077442481930012430c514813315ae25c46648e3b1a4208143b088ed04ea1f8a057c01100ae01c40c081790b8205e42588f9303c603dc04483171bb21fec37d80af01aa060c1be8c6282f3002c3358179025608ec1288088830307740058871001204cc2e084b115ae2fc410281e303d21bec5158cc903921d84708888f04023a22099c00b10e219ac22b8697047618fc2a1854b1e2e1c846bc401180ae01c40058871024a00442e081330a9e15f44fb806501aa28fc4298ef48267002c09287250012430c5148ad7102a33240e4875111aa04cc51f818103cd04ce3fd825f1629004602b8071024a0774005887103ca15f40c381ed06a61704258827909d200441af8bf100ca078c09942798e82256c41841e5824a1c940ee800b10e200242e084b117e208140f181e90dfe03dc0448eed00ca1fec0f2821b144208a63bd8e268437073c73c41e5962a079441041e98016205477a8ce482af437c67a815683cb37bc070825a83bb0aa430b4125801619ac22b8543157d034e25f837d01a62802038d11100e20cf4361800b089e04940f88a9d03ba07ac8cb8a9b0e56324c2bf8af51d220b5c0c989a30c3e054a0eec07100ae077433191390c2d07760928a9d03e201c402b800b0d863a4461a822907fa1a34102821b186a3a440c9833d089e0e8c084905b134628444fb8ff505ae1ebc129822c824b01c402b875d024a465c0ee85c10ae640e434b81930f523d640f48aa513f6022474a827106fa302c57b41dd80161ea46ec8a4320b603bc4fd85550bb5049609285c103d21a5c3d48f591e8e290c4fd8a6906fa0f4a092c00b10e21ea413c84b1024a29a47c981e503c60772092c4af1cf2049406381cd071203d45d682d284f31a5c7ac8f4701de39e453440d3839a3ebc0ed4071a222034c0f59197240609e45148a9b153a3efc68e872b15ea064c2bf807084f31b0c0048279102607a42e083f3035a396a13cc0d3232e1ea46848a2c81a700240698a29218607c454e80cd15c2212461a841b083a06ec34682050ec223b413a85c11c1a0c7c3f142758016113c41980cf1d120cd415983e281a7002436180d3102607a42e08e5b035a474a0f4c5c10375034e00480570d8607a46728de7145a290c0e481ad15ae034a0f4c1bb15ae1ea41028a2d0392332457b41bb8842002a069cd9b0d020fcc776875122a210546f78ae111aa0c7406f87c915a2141a02bc00b10e2034c8a080570f622a8c55581bb03d200845d341bb8df634245194057a282034c0dd800b10e207a4044805700161704335812b04760946032842f002908ee335833883d3002c1f48427130a030c8088d1907120e1c14c82450e6906ee53a800b0012288c53b81bb1c76108451c40d381a629fa0f3d0df19ea03da0acca490042390c0f3881481a7034c0ac8a75001617047c984b1040a07a40328a3903c603da0f4c109223a022406f8dd91eba300a0f3c9670ad9034e3358159001607a411480d30256079c51f42298cd6002c43881f110920ff40ab821b988a01820f4c66b02b2002c76880d3025602240f3c065070e08e488e8c45085e39a42188b8f016107960058de70e3e018450a80c318820e2407741dd80160c5c3d48ef8839f033c601415994fe056433581dd1452073c8a841dd94ea00240dd415982b229fa095c12b001505660ac8a75039f00240e78a230377170456b8cc9062a07240dd8814839f002436180d319ca02240d68a2283771d8444780cf03063a220d6ceed1f7a10544d54159801621c4888915102ae26cc51c41579dea002a099cef5011104ae34e81b1157d048e0448a231b2626f4340856481ef002c4388ef481271bfc3cc406180ca3382005c81b001501662c185e502561d8446783470436080a029c70700771f8c00640198d0e03dc36a400d91661d8407381588017002c00c800d007614cc04984bd041e014c12685330bee0c4c04984bd0a62016433d828d0a69016612686fb05c61704684848a80a717dc18982e30b82083c29882bb0476130424585350cc60c540ff87bd0fe61ce419b8e890ada175463c403b801a002c02982e3041e0064299803b049a1bec32485c10bb60c9c40a405380160b8c0068531041e0064299803b00a619242e087bf040a12c473f85d90b1e23e4254813f0e260ccc1e083c301d62e647cc812301160772029c24d0c92122c00485c1062a398c16586fb1682148c3df8e7f0bb20f0c320899711f222c411290788077002c00680190a6614c401d80090b020dd41fc828f037609e201dc00b0032003417185330c9217041078531040a12c471780531cfe1764147831311f212a401d81bb0a6a198c181892d11264c6201dc20f11f2122c18a803b132e1c0438987eb0f420a040f48215042e1cfc3bd8534801b00640058061001a024c0f081570e760942006c01900aa002c171883302661704102800d14a20a245298a551b9239fc2ec86fb11f212a46ec87bf04520172006c00b0032) (ReplayFast.packedGroup 6 0x408413884930f1100ae008875d00162fc40e48cc907d200ac42386810096030c6d680b080970724664868d040a2bda015c7d71c6617a43a784c1113a0a1428c40178096005c008802a80af19246aa81950af500ae6d58ce51d1e28f451f8a1d140a27ac8118b6d199200aa026c5c10c92402a025c13522a2005c0088135230e0e8c25e80570d161a2402581f1153a27dc508884901aa1ebc20d8e8505c9012e3d48a15135227ea01ec5551ac900ae3a7802a806338ec58a8def063a10540184017802e0044025808d1b36013406686810d0a01c401e8a3914f2392451140719b36480c3d48070811b012c8a08011097a012c1d1918700ae1a0400b84f3011a00f4901919700e21ea4861809f85862a6a038c00b089e2a7408d8aa4807b002425e877b09c2023c06f87210c8a16dc01e80710f523dac4fb407193f603bc08640578012002c2278833186a28b44fd8315109a1fe463185fb056615a40d7404b8022002400b824b026a3394025818300e228e4776809f200e2db43e8875111aa015c53a8665144621143c88bf1045501c600884bd001204d467280170096060c3c780710d021a2c344815902ca3bb40b8867f1cca04b445f863f252e04da0b8c011001233940c1816503d61a24345800b089e3bb404188e102e2305408d8ae1145505c642287d10d8a0ebc54d83cb17e20a1a0b2c00b089e28fc52087d1023505666468d6f014e1c84754854b0c8901c609a8159002d012e025868502b201c2025c4bd0b82012a0acd27f108e1f2477041358022002c1d183e9011a01a60618dad01621e6c6b48bcd00d2135a058c0b102c9048e0a48014811b12f42e0804b0c921a141318135108e22ec2f4404b80122a3c51389f516320c547ee8c62802f0044046804b230e0af48a081230302005a091c011230e0af4091866f002e1a0404785eb0e4212743224123a30e005c340863f0e42023a00bc017186a31bc54e855513f5012e00884bd00960024046815919ca05c409186471472027c776818316da098c402874f0db629d44f881b50c81048e008804b011a05640b881230112436404f4123802205c4025808d02b2002409141718022012c046815919ca12f4004861702e2191c338866f00de0a940bc80890306098c740802314523bb45f88e65111505e6008808d02e2191c0258159057a05e40c0c6810301060e51381ad147906062f585ed12261c8432241798e6e1a6c4f54171802202340258159097a00240b880890126401c0118a2913d2288406a8e791cca145a011cd9315c21054340802282e30af40b8868112ea1cdc1888a3f02d628da0b8c2350c7e244c921415980160fa4061884109720564233846b0c66092457e4159847a002c1f48d1921be40441088db908f20712034c00b07d201a40a18873037a152410640c3801619c4337806f017f0a4c0cf40a18972002a049c4bd151e27d41428b190aaa1782046c08d13ea0fec4f7408d8b8238bc1428df280e309ec0e3884500af288c6c98a38809b367451e4011903601340088a7f0016180450085fd14de07342fa887100ae1bc412a807118ba33d41848bff090501c600588710ace2afa02bd111009b206c03880110016013402b80930a9e186c378818080c317d42c580770c350136038800b10e202340498061039a0e2470380f5009a2f2c2188bc91d32453203bc9d50ebd0186008861b0bea01c40468093017e0cf4005844f0142480c030903915ae211c1d1819313461bc416380768143004430d85f500e20234049800b10e2138403080c30bde0d441ed8ade8127004400588710b160e240618178811b004402bc5f500ae024c413809300160e1c438808d0dde19cc1bf8beb0861024e005842f0009023600583870b6616d4218837e80e3023400885f50016024c038813302b218042e080a1039a05e4005887102ae1a7c13784630de5056600580710126023409980110bea21c430085c1014207341c9815924fe1a045ef85eb0dee0694489858725cd056600583e904f902864fc89f71dee27a2038c08d03d600442fa800b10e2465c9018071014207340ac884702e21a0462e86f282b328b450a8b1d154902868cb860113f2279c4dc89e880e302348cb801100160024050807107820fa467282be81430044050860113d627ec72489e8812702340f5801100ae288c4cc8a771b02282a046c0110bea0234049815902fa06060ab817882b3002c00885f504ca162c0e6815902f3019404441598016055c3f685b31f0a09b2049c08d0cc600440ac8061001217d4005887107d202fc56b86010b8246140e68171153a28b450a8bf1062a072466481ff102a1d44744809282e31f3461a8e910d020ff437b84830b361e5a0acc0110bea002c4388a230b1607340ac866b0376097437941598b820532046c0110bea0024046805702fa04940ab80890c0217f42e080d30e36096c4f484c11441055e00588710c66055a046c01100ae00242fa80a119ca02fc8e986010bfa1704069808d0e36096c51640d393ee1304532408d811a205205fc00b10e219ac22b869705561bbc2b1849c8143002c1f48601230a01c613e800a80af002c13280a10b15004640d8010806f1d443b087990b06194473f4013872602fa008c00b10e2015c00880130a9e034c50080d510a605c4420401380222a8c0098aab0df6)) (q (ReplayFast.packedGroup 6 0x2a8c3ae801114660c540048833021a0414597802714363a3c0ff8c410f7a0ccc71f80d70095009e008800715460434597812d14660c54004800b00d22924732813514de29fc0238a491cca0e4c18a8aa31532184c2608aab216a0b2c3de86410b06009c0638d6d024e04dc0d580df0c8e31fc36a88a90db5009e5ad80270e2d04de0238393020a113c09383c901be34ec63f863f08261a042dc41358a2e086c40a412d800e0044519831500122a6459785c1005e1924067801902de041408dc98f001904360088007153228043038aa314660c5400480f981aa15547eb40e982b21dec27086ad0a25001e40d8006819b37ac36d844b10fe0c5406b815d066902360328a3c80e3023418b807106fa1fe481c83cb079a0e9420c841718c62db4445888303be0b0c2ab8aa480e327ec03889f881370df47b5408d948629043a9870301362d9a038c703058500ae7fb89f4802f191c4bc4007802e00440058007005601c404681f1153a03a451f8e8f019a07ac54d8a7501ea251468d879b25ae17ca074d05b14e90236038802b000e005c19e801100160234747824b019a480c8cb80e91a363bb48038b6d0ea21b7c53b88d5122e29e408f8ba081d303d44a28d1b01271e6c04940cd975a173c07c408d80560fcc0158007002e002c82d8ed080e300ac00891868057002c00b80070022113c0158a8f00e228fc74787fb011a07ac54d87d119261a0453a80f5109217b40a086131ced02365d68a7480e300440158a8f000e01c400b402b800e005c008800b005602340748e8e80eb03d4066806b128a01d2074c0e9021a29dc4cc831702d60b0a086c0930d020432049c0f51c1e17cc30984c701250436174884a81d3092c3ae8389020a2eb412b8abb1dda401c5b6874f112201045a68a5e811b004400b8007005601c4005844f011a03a45208165192503a651c80f501d21f243f6882b1a3610c43569107229903a675981ed1a4e18d2046c08d021a2902066c613158d026e3e8809b108d02365d68a3880e30cf4005844f0746109c4c2905b0062404455d8d1b0d0a190c14c808b0f921f643eb87d11096268c0bf9065002a1d2c36c8a5f0b3629dc26f85988057001c00b8011001600ac51e8e8f00e22a447198ba1109208541fe914d14e501c65d68a7280570044005905b14e5001e00b833d0022002c22784bd00562a3c4fb80d5005e001c51f803103e22a7461a8e9116da1a2c4d18ff505ae01c43318a11067e20343d78e8504a61b1c73f8e2312de170c26840718062046a003c37d01aa1fec776900718160c5c5b687610e9e1d443fc8c631196224445a83cb0406187444c80070bc203a4255901c8063002c213898521be404414c808b011900ae008802b230e01c474788690016113c41987a901de28546208c3f00623592038c02b019a01c2069c37d13f501c600884bd0056002c00b918701a6046c2b9807102c9046e005838707d2109c4c28d11202222bc5b08c3b053d034e25e810907e601c4066c37d04d501c63ae900716da3bb473280cd007b04e44fd402b8022005c005802b1d1e01c401e809f87d2109c4c290df20220a64045804d011b05240a1801500de1e7c2cb81b0807b21a468789eb18c6035401e40718eba21a44fa8a0f03fe38fc2aa8c5480631efc2b4402b8016004400b83870062023404f84f300e200ac1ce837d062e27e437d82c28057004400b800b070e00c425e8b6d011a01c4015868b02ca3bb418b81b713f2033618b8e6501aa1fe41e58888813f0e1c01880710126131c15e8071013e1a2c68a8a3914ee27c49a08eed06fa06da04fc071192600ac1be89f8812732b441e402b80e2212c649802b13f203540b1408d80160fa4026806880e315f40848a3913e203541be81628063092c3ae833d13ea0df45f8809304ae2a4471986fb169245c4649827105ae064c561402b96da0cf422785cf14822e8464982d70d16268a00bc017145200ac51f841500222a3c0048b49153629d46c9868b0045005e0088017020a00ac0048ce50eba01c40188a1d1cca3bb48038b6d17e2222c1e5820119b100c60088017020a00ac0048ce50eba01c441980311d1e343c50286e112aa38fc6e490ef0097205410d86aa806300440158009002e041467280710096092c3ae8b6d19923ef43a787610ea223ac45d88d500621b84046404b8d0a364c0254071944e28f47de841503362b82015c02b00e22a745148011151e07c400b81050012430c04f8a11108e332434586890ec21d443d788b50bf2226473f80e71836085c16c409f953a004454781f1020a002c227824b109230d453a809f0ed2030e2d58140813f034c8cb809e8163069c51640718056002472d8011074602c48c3402b805628a40088069151e0e8c025402b801200ac1d180110016113c03880c3019a0284515810d8fa2059a066c0110016113c3428b591dd206e4324844a818700440158071074602c63ae8b6d199235543a787610bf223ac046c31517e22274877881504ea223a038c3a30016113c4198a27141e0c540ff87bd00b900ae004801100d2002c00b839304960fa4082802b144e20fc5ac822f14421304511402b802201a41d1802b009717e4025406980160fa403440578f3602c2025c68500ad00ae008801714e600440e483150eba00ac28485fd09822a4437d8cad102a) (ReplayFast.packedGroup 6 0x8de26c8d6a845f02ec51c422d8b820b9c099906d13e108ae4058162845303f467f88228443035427885dc84370a3c30d905c842f03f436642119eda2802107ce43025908360e484711355080625d84b7219244ac777814325e6036a05fc669017e19b20ffc8c3139907c66a181368227432408941ed870e109c0a2912b0a7235f20f5c6450a92215a0f1cd5b03c507a6937899b14ad078e3dc87b703c615b20f3c6850c9a2d64774844a82ab3efc68e8155184d06664bf848a8317310c6cb8ae30316066203dc42720b6446c1db8d1100f6120a0f2c2370fde10a414c8ff283c735541cd884710921a2440e41dd8176058a0a2cb47085e47c2003c007028900b6003802c83a7001c3b741cf800e1af20e5c00704cd071e0038b1a838b001c3864025800e009200fc007003d02ce00380b2801f001c00741bd800e31620ddc0071d4d06e60038d7e836f001c1b441b5800e49020d8c0071b3d06be003898c835b001c38e41a7800e412a0cfc0070e5d066e00386c08333001c3084195800e44d20c3c00723f1060e00392d48303001c2c8417f800e4af20bec00724a505e600391fa82ef001c4d64171800e15420b5c007155d059e003846482cb001c5184163800e11720b0c00714b50576003844c82af001c4ff414d800e2aa209cc007152d04de0038ab6826b001c5364133800e29f2096c007143104ae0038a468253001c40c412782ee3492092d05b1401047e68580148237001c55482710ea2235436f8917155e2fa4657811f184d044e037828b1c2d043618a816116b503e6003877b014e11043c540d7800e035a07bc00712b249ac10a8239016611a451840d7902a376418a885a812708e40498b630ef90176003844f20b628c418a805c817b28e40848a228163290c0848a2c815f2094054c1a30ef9028600389d0813f2944513840b059d024e0a480fd0d5a10ec5b881a880a3102c02840778b82074a030c7450691013642481930bfa02047fa82d7101a1ad439984950ca61a4201ec0811fea08b2018c0070a66403c22e402993ea416c51e402781ea25140ed402186fa17f484c909118aa37cc40a84a306320c6c09f87790b1e0f7c4c94011800e11da005c6971e8d001e40d80110042001c29a802700120de4147800b0a9e0182013c03d000e0044013812505cd009e008803d000e009c075815701ee33d41498afc804f001c01e820f004e004467a83170042001c2e0853503fe318c1478ba7049a0b9c307817d0dc61fbc93a4027800e0c5c008800b041e008429a81ff10e2406a008c81b000e0084013848b041e004417185c1007a00a477b824c8023001c01e801105cd009e40d800700621c4c0058c8b10ca10cc42c859705c6210c2998c2b004e1cc43d88fa5051d00c6003820f0226001c0108585006202dc00583e9009a14ca010c02100c3001c173404b8b82315432a8651138a24e415982c08043206c0038021007a012c09285c104520bb4030828f0c363d22030c00b045221c40e6860f04fa330c5a783ef10561292025c00b004200f4003820f00961afc217828f00c2035403483131cf21704335812b04760052034c60b00ed012e003820f049a1bec010803d091614fc099403d800e1c4a010c0070016008443280270e25008600387130023206c00880070a66008400380b70016027c2c24021800e004429a820f016e122c01090a50499008600380b70022161429980a10d0a0fec2e086490f260c4c30984e1004220ac07985ee80433b2c12180bd0f4d004640d8007016e0044299800b0afa0934107882f006203ac01080f50396024a010c007002214cc05b800b0afa0934107882f006203ac18b81eb004213cc5d385c50b8607f480388768043001c29980b70022002c2be824d105e0af4217879b0bd6244c3ac84ec8023001c24580111036001c05b824d062a083c686806904ed0046004881b000e122c18a80b70a66083c00884c106260bb430b83fb0bee01a40758bf1004239941104021902a43bc0574011800e083c299828f097a035471780e900d20c4c176861701d62fc48278af10bba399410086590571001e40d8007001621944218011009602c48cb87fd00423afc5bc8bd0804302c4005800710ca012c008843310b2126c645802105c62f341a1866310d212f48c385c10c923154102803d015102c6010804b0016001c0088c8b10ca10cc42c85970f920b8c4218bdd17a630ac29387b10e6202c4054ca8f015227da058c6631d6e2a444fc80a98c923152025c00700160d8400888650866253c8a0402980160e147ca88650fd630b44f091bd0029008600580070022008435c80a88043002c4328387054500460088007004200a48cb884300961ec4094404b80160b8c7c4842d174900a60058615128632fa010c00700420664004800b10ca0b8c421802715761ec42a68ce514ea288c324816f1cfe38bc00c811a804f310c6148adb18310086003800b152229cc014918680230024003800b05c6210c1a683610f6200445988abb029a02c4514401180160e147ca88650fd630b45d940079036001c888800700220084013800b009647b482d8a7e8097001c55180111532002c01380210096002c0b58aab0afa29fa025ca6f00ea29fa010c007222200440038a99140238bc1be8607004e2a8c018802101f1009e0039111000e)))) (q (q (q (ReplayFast.packedGroup 6 0x2d2418a868b0d12106c6a78b970ec1018e023805325060044387824b00c60b8c0568a910dd2289c4fa87c1062a25c46a787c30bca163c2c188cf0202043e10182910f3104061128d210696038c4d340ad8bf2018c017c2e30c9a1f0441b87c30f560f841e7802e810b0d140874063801e092c02380532506113c0428e3315221ba45138b49062a106c6a78062810b003c1258053089e02141d18d5b0f862db40528a2b199235548a740a58ea61f445a480ad0f82106c035408d8aa6197c864855b05421b4c0378681028607aa042c00f0496021405d8a410ea61f441708d5b00c71f0c3e0806a80a7011c02982e308660294031802b8ca600aa031c2e3045a0b8c3268837078202340128d190506018c22d8cbe814b014c05280bb147a29cc1c38c6b004a10cc0a28adb21e1029602982e3008e193408080bb106e0f040bf8b47014a2e62080c05308660b8c326883707820234012814517a60404878408d85c6193441b83cf0111014e00780531d1e0234539844f067a018453b408d80a63a3c0238167001e0cf422781171c66023454886e9141e27d442387ab16921a040c98a930f8601ec1e090c9106e191c0fc8ad71cce268c7fa82d704a600f208bc0531d1e059c007833d089e01840d9810da09201ea030c7570fa22d24423868b0d121f0c6ad87c100c2268a029c24b001e014c53991b90f86113c05d833d1ab629dc056cb6d0ea61f4464987c10d16030c2c189a3120e0b5c1a44053801e00441c38167008e014c54887ab16922a4c1fe80bb268a28f402781ed042e229c0a7405380220cf4023844f00a627e430380bb03ce013c52040538022092c22787530f561f445a48d1b108e0ff405d804f01864d144338a370a9608da027c427028a4d14354854509c608dc3d94047809e04cc027805302ca0c540238869029a07041718971025a42dc0b5821f069648a40c7875702720414227810d0746001c28683c11a420cd4056811710dd0436171818f02ca0c54008870f020a04ac6fd85f90486193c08683cd02de07d419a80ad0075090e20888611266192c2ce846e838321a4096814d062a087c1a580df0eae003c0de88470e661a045a5813280a7013c02984331bfe04ca029c047009e05e482d8132809f011c082844f009e19d4029884305c6090c54886e9144e283c84e87c1139e0c5491480bb1a9e25c42f2805b069623ec487818f0a1a108c39980811a7e1e5426781a989f62032003d1c7085a346456d885f21e232fc0e080f315da0e540d48db7122616f45da8007027610fa121c047009e113c082805304770b8c3268837079e0f843e187ab0f8217e4017c16f005d014e33a8e8f001e014c7198a910dd2289c507909d108e2d2418a89cf0836353c39987c11141014e33a8053023728ac50983151992353c4e78d5516da453a029c7570fa22d24423868b0d12356c3e187c100a62204030c05b1fea0b5c487806080a71a2434587d10c061b2c58881410ea2268c10f89090691013e023804f00a60e24012905b18ea36c46c28245197e3682029c04f069e08ba027c0471d1e0414027802914e5013e007804f20b62aec0238105089e356c3e18a7716da1d5c3e88c930f821a2c505888100b637ac10e890f0b560d22027c00f008e2bcc5a483fd1bfe48ba023c1050236002402382e3009e04e40a68165062a25c42fc85c10c9239fc40a816f0032014a027c04705c6046c0048011009e2a4451387c1062a353c3e1858f047608f63298e7f00ed08ee18a8d4f05c61f043e1805b1206163c38785fd0ca602540678076809f013c1d1804705c619342fc8e67023f24ac41b87ab02de1f04017c05b0c1a245c45f85c1005e09842ec8d8d016b123c29b404f808e046c0828b2d19ca0b8c004864d0bf202ec733892b0f562874520801902de1f044b8805b0b06245c3b0800d0a6e3e042e480b50c5d011e08d824b089e003c02381bd027205340c481650ea62d2418a841d0836211c34487610282348436386cb1cfe0b0c38287e2808f113c082811b023e059c00780090726092c0238e3315221ba45138b49062a106c1fe8d4f0f8601ac2a9804f0ec901ae2c1898709ea2032023c44f020a046c00785f91ab6011c32d8a230f82098c3e18cc91101011e2fc824b020a113c0238fc11ab61f0c5b6806b145633246aa887f06d63842035cb4919261f0406183591441011e2fc8d5b002204142278781008e184c035865b106e098c1ef87c1110226bc16386db002a166c74e411f801e047c0be81cb9692053208fcb2d19ca003c004811f010a02ec5208b491a9e1f043e18358823f02ec370411b8726046c2198c3b039608ec0128c6b21ca36148d08cbf023d08ee1178132839710cc1c98dfc831305343a98139001e06dc0dc81410395046e00781890236416c815411b867a092c11d8139029a05ac095870316921d4c20b841902350626007824b089e08f411d905b04863f0412487c9031238ca124d1b9108e297c0618a72848708ec82d8abb23720e8c19e844f09e64264539865b0312112c3e487c30f820b5c2c1890714ee3a043a983488313196c41b81890b8d08f600781bd029a2d2442383fd0d0204cc9a280f50eb217ca11dc24b089e08ec7e080bb147a290451b8b490186324a11dc075045d00c62e980308473136426e8431268905fe0bf8ff713d5) (ReplayFast.packedGroup 6 0x2d040b54063802e009c0ab837d029a04ac60580110e1e00d40de8137108e21245708e9502fa04cc42481930d02092c3a986c3089e00b409a860900c61d3c04188c111c6235c4e680dd09f2425a031cb8b0afe1e0c27e82b10abe24ca016c60b047217aa013c017006a00b4023802d002e009c434812d029a1d4c01a81bd026e211c34081330c1e416c0b2821f1a82306a016c017004e04b40a6803502f21ca40b290b702d631cc0994027802e00d40168027008f038c0994027802e04cc00b8137037a00440168105029a1d4c01a8027001205945a48847062a064c20d8d21008e04d42fe806312e22b5c102803b006e033c74482b30669018e361805302a601362bf81a6805b005c0958133006a073400b814d0c1e009c0b28e3b026e21ac6c583930059005e0268035002e0024434837d13f2009c53b404d802e002401a837d010201340318a7f17ba0092031c0e30249013600b80090102018c1be8869006a1eac069810113e20cf446f8e670f86297c3dd87d107461d4c361844f108e21247ba868f13463fd43b2856d12460132080c01710d2018c04087ab032a034e00b8009084e00d482d8145268a034c34f84e30a8e17ac24f85c10ca617d464d4081802e0df41bd8009006a020411740dd85620c14406408181760372031c01706fa21a4004803505c6018c0408a01013229fa031c017045e002401a86971eb2074a00ac44f067a018c00a401f817e044a00bc017003e29da045c3d112a900561d392e7002a150c0a4912a803f005c59180110e1e00d4045801f022e1f0c3a987c11cce163c22786c30746040451183151a42247c59b810e822f022c01a8b23002e113c36180110e1e0e8c08087cb021f29fc6918a78803f113c36180110e1e0e8c080801f14fd040673387530f821f0c3d587d116922b5c42381930b0615b42f2858f11ea1d8445c8911119e332411182d7021e247c35a820310221c1419983370a6e20d46c6408b85c6020400b8a7e81032c8c1d1817f006900f63e8811b108d005e01a808b007a005c5158b2301c62aac18a87c115ae353c3e18cc90392384201ec0351646038c045801707461b0c22787530f821f0c733803d0202286c31c8a33043e160c18a834711ea241c0c784230a1a020469f87950e6606a41a441019cce1f0c3e087d115ae211c347810105c20dca080ca030b06021647a810e807b399c3e187c101c60044387824b007a28cc2c7831512e20214500804714de17f411e4085862a160c3a981010109038e2168f888193080c5ad403d8496399c3e187530f820e8c38786c3089e1f445a48ad7108e1a3c06489a30b0600f4492804c81931f0c071408b802e2c8c01a86c305c603245158aab022e284c4e78cc91aa207244d583fd03361f04708857125ce150c86483b701160ee20c4c3e508fa34644144117802e0324515831505c62aac01a86c3089e092c08b89f924ba180406a83e107be083420e841b0f82049c44988c30bd2273403581110ed2011208bc0c9164600d4029819a819300d434b8b2305c6005c1d186c3089e1d4c3e181170312286c5198639043e0c549148d5101be063c2868b1d1e6a1ccc38284c70f82049c2f8856d118617d43078779037e03245004189874605fe361844f02872d243a987d1108e064c3e187c1213204fc20d8153048e038a08bc7c30ea600d459182e3002e0044387824b022e28cc18a8d510286014c50089c50f82049c2f281010999050e17191ea822f092c3e183a30d86113c3e88b49108e1f0484c80e3027d005e5918011006a416c08b89f91eda416c4fc801f15561b0c227860101aa005c84c81271426230c4e68e970216299c06f8268822f2c8c82d80350022007c19e83a30e1e1b0c22787c3022e050c73387c10422053e3a987d116923dd4423868f1346088c16b86b50e0a15b4468810f010a279a0a1c0351646045c3e1905b0022007c0a78a1b140203543e090991d0a15b444d8c550c8e47ac089c6970c7e050c02b81f90672044a0a7c33d07461b0c22787d11692211c09fc11b024f1f0c3e090990b05046e0c988f5124a1b5c20f41178f861d4c82d8427268a2f8c21781450912085400284e315ea1f0484c85eb0bea163c09f823d002e0e9c077410f8ea61f445a488470d1e107c588821d007a1e5427d873281c71d4c3e88cc900d5018e1d182c71fce268c6534017870e109c6be81450a8a082c2718017093d007e5ee801e80a70e4c3c34047872607343c08365034900d60238053027205340ab837d006a059418a8063025a087c60d80e301c2043c0388136821f324c0fe80a312a5018e029803502ca011c0e281570272113c125807100c502b609381ba810b17942c788cf021d018e0a6837d0ea604e400781bd03720624649841d083607f40a087510d9e22544848045010a0d2201ac053008e055c09c807100c60cf4029814d0ea604e4227800f02ce06f40bc8e8f192607f468d81550d0204cc03d816b2192150c01a83b30c89018e029804702ae04e403180719c5e0b8a031c24b00a6011c008814d0272113c00781bd0372062468d83fd026a04cc9a2804f046e152c0384053808e113c029928300c602b454886e9144e283c84e89f5062a02ec4e792291a9e0d2c07180e10a1a2c746908705136d02b6227804700a6018c11d9283001e3a3c08d80611926)) (q (ReplayFast.packedGroup 6 0x81a038c001002a006403880bb1492008c51940718032000400a800b0022183c15584e702f605cc274825500d62b6416380f301be019403880790046072460d8a37140a049c2f48761108e13d47ab824f101901e650e80a91f6101c6005863d004617f4510406b87261dd4185823280bb021c27e404d8eea19f4655896519be0e5488040238c1e0aac0bd84e709d203cc0b982550c660a5498083b703e60be200cc0150002004400680191eda280405d8ad70b82194c3e0883707c20f7c3d5802700b6183430d8917117e37e42ec801f9b1a0cac05a4019802a0004008800d00060cf4361844f001602ec00c861b0046035484c8127118601245028a1b005e007c08d8e911429012606a82731d2d00be46189cd108e212c085818f0bd1008e51b801f160d006600689eb003e4b0a006c0031d660eea000c0010266008c0008139001a01c40ab400d80460b8c000800d02ca0c5400a8009002204e422781051b4a04d430181b70ed219246e5820502de1b6c00c829680470004099800f000200340b28315002a002400881390e4a113c01181c502ae2db46648d550ea21d3c48488e3005204d40db87691e821f1409680dd0f92379410a8c1b068e041c061874a8053055c00780090022059418a877305aa138404087c912ae1d0c09681791de221240f78d388047003c00a800d001200040b281390e4a041401481350c0606dc3b48b6d199235543a8889512121f1402081391aaa2db46648751116a1d84082844f004600bc73f80cd01ce31fa017c12b11321964015c1fb00b900a66d28010801b000409c800d02ae01c40008133000204e40068157001e2db400a837d002207143928003025a1dac0138135036e00fc5888f41121e1b7c3458f031095009e16a8e510099003600a8001001a0aec099400d800200540998bad20b605e2000c02700020b8c25e80bb001a00aa013c001005200540178027020a000417185090176399c3e18049144e0c543e0856d1bf217045948653117236343c6852f02962a4a024c7c305c6399c05d8015089e19343d587c10b060124163807d15b626bc36d85ab1bea089c51b40498c9a05bc3b0813d0daa0f7417b818518fe2882017c01500020aec014cabb005e29ca013c00105c600540088da5157602ec539800d9cce193408f4001802a000400488690212009c1174001804e0004539806b001d00060138a73001a0054007802700222aec05d802900920cf422781e700022b643e18b6d13e201e4046808f162101e603e868b02ea227c77e40018ee608bc27582011d8214b42948ca50ad608d400081a107e90036013800f001a29cc035c0a3144500360138a73002a059c0138011001a01ac05d8a39001e009c55d844f020a01e41c4801502ce109c5ce90c104324b8411f8363234206ac2a28505011f16ac52f406b87121dcc1178427173a0864970814723420d8c25b8119022a0c8c760400d820a0032014c33d017900360138a73004e2aec00a800f0176196c0938b6d017a098c73f800c804f00a4013800f089e01ac56c80a1011e289c53189f5141e354409381ff1d2d023e04780a399920724046408f96da1f0c4f48a03011e2882050c029014200ac0138e8f147a059c00a807b078220dc3d586471526025c02b40a1805201ac0138ad91d1e059c007810d16da1f0c4f58a05146e023e2d58deb011a1a2c44f406b80520054008802702ce003c3b982d509c21f243a18849108e0bbc1fe8681009a0e7c04e8363011e065c07f404d89c21dcc61882130be500a60138e8f001e041400a8011089e00a46d28ad90f86013466481c91aa2023451e8047024e17a442386810f561be4549404d944e280c51085ab053a10d46f58193011900a60828015089e416c0148a050ed63acc51b85e30b5604846f5868b0119009e00a802706be00242be82cd0141009e0078027002a0044227806b062a33240e48081011a298c3b4804c811b1f0c6ad8082809b3324125804c81072db42d1408196760b5410a87c90696211c06f87fe80d71f0c05d80150006113c5138a1d13d2356c5b6860703ce01ac51087690b56092c2278b11113e1a2c06187611d22160c04680b080d7000c0748fb0804f003c00a84c10022000c22787c3004e1da45318a2116da356c6aa84710b45009e26081050496009c031c1c908e201366a88034808f2b5c2d140358f86049c3e0802d8bd201aa013ca27144216ac14e81410869005e3cd86f8802b005c01a8063008e005c016812d029a009c0ab8753037a04dc4238849032601340b28015026501361be8315043e028c0818c1b01c2254a00ac017026e0534013815706fa06f44248753108e064c03183a3005a04b4008870f006a1b0c227833d002a3dd44d18ff505ae09643b282b5029e18041024015826e06f44248193029a1d4c00f804d0029018e00b802d025605e418b8080805b005c0168132802b04dc1d1814d0ea6113c19e801502aa05aa016c0630496005c0a6802702ae1d4c01a86c3089e038c0de8137108e21243408193005a05942388d2102ca21240ab88470326004438781b51272012c159815304062e2c46688e701b900b6071813710920ff41d18753089e0cf41c3814506ae2f8c2b880df042a268c300809b0e6600b458884fb0269018e00b812b062e018c040c13305c6005c0a6803518e6) (ReplayFast.packedGroup 6 0x405d8514800300040b18003000e00245db80f0801300040b180f10006001c3f582e30002058c00482270d021dda003c00102c603c40008003000e348c0b1400780021c4c173800305c6000429987930002058c004800305c624a4003400980060b8c00081630a6619342c4400380020b9c0008009002e004c001801b02c602dc3e0800d0916332484c88470d1a1a3c5bf400d825e003200dc001016e00240b189c300361a3c09385e880371f243bb400d82c6194c2e0800d051e186c5f9400980021c4c00980030162002200bc0010301004e00082e70002093400180090036005c00981630916416c10d401b80020934004800302c6005c009848b01e2000405b824d0fa20dbc340860b13aa17b42f586f100d2136414c890b01f6385c0b6801a802f00040b180f1002a005c35d9246802f00541f28d66802b1a5c364401382c602dc009868d0d1e014a009cc93016d00260008128800b152c11a400380020b9c00080030b0a14cc0b18005002202dc004900f078203c4299801306260fec17a401385aa0274415842b1a31002600080030b0a059c299810d02c5000e00082e7000a00443ba80010a66058c32d80b7000602ec0758009106e0f040098313057a0fec4b484e90c660edc1dc89370245004e0b1853301e20a3c0538e2f0d5a0562004c00102c602dc05d80eb09820c4c1fd80f103ca005a002c00105ce00040028585016e09343e881670a66058c004865b00260cf41cf883710920f041fe848108fe34441da40138a66058c32d816709162ff403d4009800200142c2824d016e14cc0b1905b0011001600082e70002004429981630cb6004c1478bfb01d600142458e2f009d001600081630a66196c41b83df213202dc12687c10b060012009c0010a66058c32d80b7089e041484c8013062616ac63085f70d161f043e189af0db5004e0008163016e14cc12680750013122c09380059aaa33240fe876080030014000834d002900160098005001221a400f8132800b004c00281328033260c17f8582800b004c00c812d026e00140b283150392332400e8ad70b82008c0ab81b50c0237cc0fd81f5040a123c01b4023802600640968137000a059466481c9003a2b5c3b0806502f200540088da5026a17f46e582050056160a00ec013003204b409b800502ca33240e4876b00ca05e400a8001089e002c0118135224e055c0da803f127207ec03f8ee311da0f8a002c01500260064096813702f20044000800d084e055c01381350c1200fc74b809b0356037c67f835d0482114c00284e70452394a00cc0130266004c00a8001026e00441188165062a04bc09a8769039233242fe801915ae08145948dcb0ec21d3c2c18891003a055c0da82b30ff1007609781350eea092c082860f003a02445b9804100d60e3c2638501015605ac251870b0075006600980150002004409781350bfa04dc11881650ed233240e483150eea1b0c4d583fd02fa008c0ab81b50ff207cc1e0804d0f92211c0a98b8b0afe0172009c0130012006400a88690462435a009c01914fe00b400c822d002a0064009802d005e00ca029ccc9024e1d82019c58b002227c45118a0b00660c546a88053138a1f043b98887044100be00086c3089e0cf42c5806513e2049c06a9099118600bc4e6811b021621240c885e880a718843e189f11446297c5058315204633246a8808e805b006453f8053003200b400980530002073400c91f312521aca029c01914fe014c0098019144647cc66481c900021b0c4d5812707fa17a43b088470ae21a0481580d9248e01b42a5818880a7004c0328015000202241c481cd173a086435990c1219208fc334820b2341004e00c8a7f002600641168015002208c403c800104961b0c22784f30b161f0c09387c12132230c03989cd190627c2009c01914fe005400c80110462004c016c0871445004e00a80110002004c118824b089e02ec03187c3024e426402987c1005a1da452f402d9f620724664802c80c728dc3b48062803300640048869003f00540018010803301c400f801904220284043c3151a9e1f0c04340a19eda27a2038c0150002004400f800b0c36006434b870f0d86113c05d87c300e228045378a331492035449c89c5062a354409387c10782230c2c781bf00922334085820301be075c0ec85f3068e139c1fe80db077101c630d80bb002a0004361844f00f22b6403881c9199235440938035118617a44e684f5101a1eac05080a3009227ec058c0bf015d028e4f782b7183a2712050c9eb009228da047c03f170201fe2f487611eae211a038c12700e101e630d87c300021b0c227824b00f21da451089ef056e0c5406881270f82230c03989cd022101e6125844f024e426403881c9199200d2038d0991186273449280bb13d20354085802f027e06445bb869080c7018c50e401f802a00446d280710032007c5378a33062a1f046a780bb0f86016c3068917117e170432985fd0bb21eac2ed848f1b1a214403f401f802a00040088da500f201943e08ad70f86399c00f808799920724023401f9cce1f0c30688bf00b6245c51085fd0b82194c7e585db0bb21eac00f407980fa01e200ec60f003a1b8a040c127199207244018f5b0ec101f656b8127199207243b0407989820e4c3078a210b82194c2fe85db0f56031c51682ad1056))) (q (q (ReplayFast.packedGroup 6 0xc3441b86570f862bac4a080468017002c171800707b2000c41b8647045e003400780af23d50036117800707b220dc3238003001a02bc815400b85c6000c00383d90002004405d87ab0112005400983a1042e02a455880ef13f6002465b894b14d2204401040078002000c003876b0ed2281c5258017143e002c05d8a35010229743d580f914ad002e0008a4d00020b8c52e8017143e000c003876914961dac50384c1001603a452881e314ad001e0008003061a004405d8a35002e287c00380870f56297452b814b238e1fac0598da107ee2b8a003c001002e287c1868127118602ec51a80071a9e004400182e314ba33240e48035011a1d84526824b14a215c42d28a4b0f5601240f4872313d9005e00080bb146a005c0d68f6d1f9617043d589ed0782295c5268003012e000415d8a5d2016076c52840178002293400082e314ba0c3405d8a35024e230c3e080071a9e004400180091496004c4f6893b002a281c443805f00910056171800301261182009c0c50fe210e43cd40098006009c008400780020c5c18d831910261f0c3e090990b1e18343cc88bf000e06b47e580b9065612342ef40078002293418d831900020c5c51a8315143e42643e187c10b1e1e642448813000e0cac0048c550bb627b40ad81e08013000418b8a3506360c6484c87c30f82163c3cc8489106a001e0008011106e1eac323865b14ae005452840038002000c171822b001204cc0018001000e164c0088009029a1d4c17185c10032005c3878165062a2cdc4b8881500360f0c09591c7002600746e58651026a31543058157023a095200ec0090006006400080070b260044387814d02ca0c5417185c1166e25c440a801b07aa398c499401b862a1d4c4aa838b066a033c15a83b08013002400cc001000e164c008870f00060b8c0b08a55143e0c543e08d4f0f86163c48081ad047a01dc2fe80cf0129004e000815d0315001e0038163000214c4004c0090005001e00981330006004c0a68753000e0b8c2e0801700022f4c0ae86a100320f041e1812b087a41541dc8f9921e232fc09d819d05261e746bc85ed0be601bc24c86eb0dca15ba00cc0030002004c0a6875305c6170400b8bd302ba1a8400c812b087a41540568cbf08b603f410a86b50e66204426387f90bde183c0ab40198002000c009814d0ea6001c17185c1002e2f4c0ae878f061a004438783171bb2301409889710ff20cd40ab80cf0d7e083c1d84017829a000c0dd81a7033e1c9c06b40138006001c004d03105c5001e0008a4d000600040b080bb146a009421e82e317a605743508f6d21e205a437189ec8007001c0c0800303ba03ac002800705cd00160b180010a622fb481880f10c8e1a5c0028014800f0004003859300221c3c004813715562974519875307b20c541c5883712aa353c3e183970f82004c2c785831a4223343b08203043e15d47cf4009800e000c3618009002e001c004801901da28aa00cc3d90002164c3e887530f8600645a440178002295450f80bb00fa050a003c0030002001c09b8a5d00220f6441b80bb0c8e29248f58653074e1dc42a58a7f002b1a5c00a805710523e141048da6802707dc1b8815f0b05001e00180110e1e001c0a681bd108e04cc5a4868107fa1d4c361801302ae03d4307835d1e7617c2009c00102c2073c5a4840d03261d4c30080d5002e006c00983d5056a0cea00dc76508a2157c4e040179cc6081440881d48027016c450893518e21f1a003c001061a001c53b87c30fa21d4c5a48847002e0f645f681d10ac2426c09389771152004a00bc0011499001e0018001002e1f0c0038a5514260b3c1ec8aeb0f82049c181876b12e617a45c5880c800f1f0c3e887531692001c1ec801997da15844b9909b1716004e1388f9f0025001e00087c300ca0cf43618a07000e4264093808502b5005e12580110e1e000c00080bb0f86005c52a8a4107b21f0484d809924ba163c4fc8319119a080c03340178f86092c19e86c30fa21d4c5a488470d023d6400383d917da15844b9909b04e2004e1e88f9a800f2d2400080bb13da049c7b6803c8007000c0b180010061000e0078003000e002600081af0395001e007800100aa000c3e1903f013e356c34580831992250450f4003800e000402a800f097a00240018161027206c40de8d5312823e7c060871110c1000e125800100060e8c65e875b00020e8402a833d0f861f445a48c930f820ff41aa82150d6a1ccc4088d4f114225040308a50801312f40008055001e00240b08139029a06c40de81571aa625040fe81b919061d4c060874f031a22444c580448013000400183a3197a000402a87c30ea61f040048a5113ea21b44bb881104e100265a48c9303261f0c6ad80a512820232003c00f00260024082800100aa003c0038161027205340de812d0ea62d2442385f9031a103420786890ec21d3c060876d0031001e07a801b0002015400b87c10f86001c5288e3314c63e7c2d08976800f00047e080070196212442383fd0d020d7479d85f28037005c00080550f861f0400d8a511c663e7c423857712ed006e00388470d023ce2003c001000d005e0008a07206a283a004c009001e004e099800d80021f0c5398a4d1ab625046a980828013000400790af07fa21240de8e33000f40d473a40038002000c0c1814c8007) (ReplayFast.packedGroup 4 0x5840048165062a398c005813705c6170440a800300221c3c3b984e11b4a45743a18157036a05ac10a8c5503be1c2460d8651009603844d0400b8012001c00880031086002c3b58769025a04d4260812f0051002e003800902ca00040b0840b062a000c18680111cc613fc0e4884921461f242f4821505aa160c3a381350956169c26385fd09f90026003800300160024006400b8ed61da409691390269002619e800700020584186801100061c944a0800b002a04b4181800915ae05442e0874f0ec21d4444888d51bee004c102801707aa160c6e5865118aa010a00bc001061a0024003816102a2250456b874f11220cf400180110016005409683030e4a1d4446a8df700260814460845f004e04d41fd92cc802717f43008042801300040038161000600440058015025a0c0c00481350026055c1d080d5219e2f04129400f854e3012006c2bb026d002e0008161000604ac0c384431931001e00383d9106e005c003800107b220dc323800d0016000c0b8800f03e240c451991eb062a02a40d191990d3a070c3b8915717721bd200bc65305c5003600b800b000e0f64000830d00221c3c0018725106e0034323903500a23ec4057809e802f002c00088430f46001c18682ce802b2ebc5628cf90071002e0059031000d003600383d90002)) (q (ReplayFast.packedGroup 3 0x1c298816317da001432d85328007000c5d792250071001e0038133000e002c09b82e30b8200240b283150002058418680110e1e2054731800d026a372c00787390ada24cc384831f0f1a1de45ad80130f9e16847cf40138ada016407288a4801f001c005813705c6000400681351b960c340b0800902ca0c5473185c1102a0044387812d001e004c1ea858f119a00540b5831f0f1a032200ac00304fe00043f580f7103e2c4c880401380020c34003800b026e0b8c00681351b9605840048165062a398c2e0808b1029003e0038165062a00040b0830d00221c3c00187250256071c0bb83c3001d0036000830d000e) (ReplayFast.packedGroup 1 0xe058c00085d300061dfc05b4003800e0b9c00380010a62058c0cc80111086001c00185850002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h2 h26 h42 h43 h54 h56 h58 h59 h61 h64 h120 h122 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u142 := (R Z3452 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2857 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u26 Z863 26),Z4031,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1536,(R u42 Z2239 42)⟩,⟨⟨(R u7 Z297 7),Z3318,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4132,Z1004,Z1004⟩,Z1636,Z2382⟩,⟨⟨Z522,Z3635,Z522,Z522⟩,(R u56 Z1178 56),(R Z1823 u164 164),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z688 7),Z3954,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1393,(R u7 Z1977 7),Z2689⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 Z3089 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z4065,Z909,Z909⟩,Z1557,(R Z2272 u106 106)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z4151,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,Z2414⟩,⟨⟨Z574,Z3749,Z574,Z574⟩,(R u57 Z1232 57),Z1845,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z727 71),Z3974,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1427 u90 90),(R u56 Z2017 56),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z162 u2 2),(R (R Z3208 u118 118) u125 125),(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z942,Z4084,Z942,Z942⟩,Z1576,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z399 65),Z3469,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1097 70),(R Z1743 u106 106),Z2434⟩,⟨⟨Z613,Z3897,Z613,Z613⟩,Z1333,Z1884,(R Z2643 u113 113)⟩,⟨⟨Z771,Z3992,Z771,Z771⟩,Z1481,(R u57 (R u42 Z2070 42) 57),(R u56 (R u54 Z2767 54) 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3291,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z980,Z4104,Z980,Z980⟩,Z1614,Z2345⟩,⟨⟨Z477,Z3524,Z477,Z477⟩,(R u71 Z1142 71),Z1780,Z2469⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1376 26),(R u54 (R u6 Z1925 6) 54),(R u56 Z2660 56)⟩,⟨⟨(R u1 Z804 1),Z4012,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1500 26),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u56 (R u54 Z2871 54) 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4036,Z878,Z878⟩,Z1540,Z2243⟩,⟨⟨(R u71 Z303 71),Z3323,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z4137,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1640,Z2390⟩,⟨⟨Z534,Z3645,Z534,Z534⟩,Z1191,Z1828,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z697 7),(R Z3960 u43 43),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1407,(R u71 Z1993 71),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 Z3093 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4070,Z919,Z919⟩,Z1562,Z2280⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4156,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1701 42),Z2419⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,(R u26 Z1274 26),Z1849,Z2613⟩,⟨⟨Z735,Z3978,Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),(R u56 Z2025 56),(R u56 (R u54 Z2754 54) 56)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z188,Z188⟩,⟨Z950,Z4089,Z950,Z950⟩,Z1584,(R u42 Z2330 42)⟩,⟨⟨(R u26 Z424 26),Z3488,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1113 7),Z1749,Z2439⟩,⟨⟨Z622,Z3904,Z622,Z622⟩,(R (R Z1345 u59 59) u155 155),Z1892,Z2647⟩,⟨⟨Z778,Z3998,Z778,Z778⟩,Z1485,(R u57 Z2083 57),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3297,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z986,Z4108,Z986,Z986⟩,Z1621,Z2357⟩,⟨⟨(R Z500 u43 43),Z3550,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1150 71),Z1789,Z2476⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1380,(R u70 Z1944 70),(R u56 Z2664 56)⟩,⟨⟨(R Z814 u145 145),Z4017,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1511,Z2214,Z2832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z896 u90 90),Z4041,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1545,Z2257⟩,⟨⟨(R u71 Z311 71),Z3351,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4141,Z1037,Z1037⟩,(R u1 Z1650 1),(R Z2404 u43 43)⟩,⟨⟨(R Z553 u140 140),Z3661,(R Z553 u140 140),(R Z553 u140 140)⟩,(R Z1213 u120 120),Z1832,(R u54 Z2547 54)⟩,⟨⟨(R u7 Z704 7),Z3964,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1411,(R u71 Z2000 71),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3103 u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z4075,Z926,Z926⟩,Z1566,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u1 Z376 1),Z3422,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4161,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u42 Z1710 42),Z2424⟩,⟨⟨Z596,Z3811,Z596,Z596⟩,(R u26 Z1286 26),Z1860,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z749,Z3982,Z749,Z749⟩,Z1457,Z2039,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z4094,Z958,Z958⟩,Z1589,(R u42 Z2334 42)⟩,⟨⟨(R u26 Z433 26),Z3498,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u7 Z1122 7),Z1769,Z2450⟩,⟨⟨Z633,Z3914,Z633,Z633⟩,Z1356,(R Z1902 u69 69),Z2651⟩,⟨⟨Z787,Z4002,Z787,Z787⟩,Z1490,(R u42 Z2126 42),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3306,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,(R Z4123 u43 43),Z995,Z995⟩,Z1626,Z2365⟩,⟨⟨Z506,Z3603,Z506,Z506⟩,(R u71 Z1156 71),Z1798,Z2483⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1385,Z1958,Z2675⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4022 u43 43),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R Z2221 u123 123),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4046,Z902,Z902⟩,Z1550,Z2267⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨Z1045,Z4146,Z1045,Z1045⟩,(R u65 Z1670 65),Z2410⟩,⟨⟨Z560,Z3689,Z560,Z560⟩,(R u57 (R u26 Z1225 26) 57),Z1839,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u71 Z720 71),Z3968,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,Z2005,Z2713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u122 Z3196 122),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,(R Z4080 u43 43),Z933,Z933⟩,Z1571,Z2317⟩,⟨⟨(R u1 Z385 1),Z3441,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1086 70),Z1725,Z2430⟩,⟨⟨(R Z606 u5 5),Z3825,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1879,Z2630⟩,⟨⟨Z758,Z3988,Z758,Z758⟩,(R (R Z1477 u89 89) u125 125),(R Z2060 u120 120),(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3259 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z973 u148 148),Z4099,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R u42 Z2340 42)⟩,⟨⟨Z448,Z3517,Z448,Z448⟩,(R u7 Z1129 7),Z1774,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3924,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1918 6),Z2655⟩,⟨⟨(R u1 Z795 1),Z4006,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1494 26),(R (R (R u42 Z2138 42) u58 58) u170 170),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3314 u120 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1000,(R Z4127 u43 43),Z1000,Z1000⟩,Z1631,(R Z2377 u106 106)⟩,⟨⟨Z513,Z3610,Z513,Z513⟩,(R u56 Z1170 56),Z1804,Z2487⟩,⟨⟨(R u70 Z677 70),Z3950,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1389 26),(R u7 Z1968 7),Z2682⟩,⟨⟨(R u26 Z854 26),Z4026,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1532 u90 90),(R u42 Z2235 42),(R Z2853 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u56 (R u54 Z2860 54) 56),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z868 u2 2),Z4033,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1537,Z2240⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3319,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1009,Z4133,Z1009,Z1009⟩,Z1637,Z2384⟩,⟨⟨Z526,Z3641,Z526,Z526⟩,(R u56 Z1181 56),(R Z1824 u164 164),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z691 7),Z3955,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1394,(R u7 Z1978 7),Z2693⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 Z3090 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,(R Z4067 u43 43),Z911,Z911⟩,Z1558,(R Z2275 u106 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4152,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u42 Z1695 42),Z2415⟩,⟨⟨Z575,Z3750,Z575,Z575⟩,(R u57 Z1234 57),Z1846,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z729 71),Z3975,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R u56 Z2019 56),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3211,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z945,Z4085,Z945,Z945⟩,Z1578,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3470,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1100 70),(R Z1744 u106 106),Z2435⟩,⟨⟨Z616,Z3898,Z616,Z616⟩,Z1336,Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z772,(R Z3995 u43 43),Z772,Z772⟩,(R u26 Z1482 26),(R u57 (R u42 Z2072 42) 57),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3293,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z4105,Z981,Z981⟩,Z1616,(R u42 Z2346 42)⟩,⟨⟨Z480,Z3545,Z480,Z480⟩,(R u71 Z1144 71),Z1783,Z2470⟩,⟨⟨(R u6 Z651 6),Z3936,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1377 26),(R u70 Z1935 70),Z2661⟩,⟨⟨(R u1 Z806 1),Z4013,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1505,Z2201,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u56 (R u54 Z2875 54) 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,(R Z4038 u43 43),Z884,Z884⟩,Z1541,Z2254⟩,⟨⟨(R u71 Z308 71),Z3325,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4138,Z1032,Z1032⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨(R Z550 u140 140),Z3647,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1194,Z1829,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z700 7),Z3961,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,(R u71 Z1994 71),(R Z2698 u120 120)⟩⟩,⟨⟨⟨Z88,(R u122 Z3094 122),Z88,Z88⟩,⟨Z921,Z4071,Z921,Z921⟩,Z1563,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4157,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u42 Z1704 42),Z2420⟩,⟨⟨Z579,Z3757,Z579,Z579⟩,(R u26 Z1275 26),Z1850,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z739,Z3979,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),(R u56 Z2028 56),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z189,Z189⟩,⟨Z951,Z4090,Z951,Z951⟩,Z1585,Z2331⟩,⟨⟨(R u42 Z425 42),Z3489,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1116 7),Z1752,Z2440⟩,⟨⟨Z625,Z3906,Z625,Z625⟩,(R (R Z1346 u59 59) u155 155),Z1895,(R u56 Z2648 56)⟩,⟨⟨Z781,Z3999,Z781,Z781⟩,(R u26 Z1486 26),(R u42 Z2121 42),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3300,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z987,Z4110,Z987,Z987⟩,Z1622,Z2358⟩,⟨⟨Z501,Z3598,Z501,Z501⟩,(R u71 Z1152 71),Z1794,Z2478⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1381,(R u70 Z1946 70),(R u56 Z2665 56)⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R (R Z2217 u105 105) u123 123),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z897 u90 90),Z4042,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1546,Z2258⟩,⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4142,Z1039,Z1039⟩,(R u1 Z1655 1),(R Z2407 u43 43)⟩,⟨⟨Z554,Z3663,Z554,Z554⟩,(R Z1214 u120 120),Z1833,(R u54 Z2548 54)⟩,⟨⟨(R u7 Z706 7),Z3965,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,(R u71 Z2002 71),(R u54 Z2706 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3158,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4076,Z928,Z928⟩,Z1567,Z2304⟩,⟨⟨(R u1 Z377 1),Z3424,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4165,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1716 u2 2),Z2425⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1869,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z751,Z3985,Z751,Z751⟩,Z1462,Z2042,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z963,Z4095,Z963,Z963⟩,Z1590,(R u42 Z2335 42)⟩,⟨⟨(R u42 Z434 42),Z3500,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1124 7),(R Z1771 u43 43),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3916,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1365,Z1905,(R u56 Z2652 56)⟩,⟨⟨Z789,Z4003,Z789,Z789⟩,Z1491,(R u42 Z2130 42),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3309,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,(R Z4124 u43 43),Z996,Z996⟩,Z1627,Z2369⟩,⟨⟨Z507,Z3606,Z507,Z507⟩,Z1158,Z1799,Z2484⟩,⟨⟨(R u70 Z673 70),Z3945,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1386 26),(R u7 Z1962 7),Z2676⟩,⟨⟨Z845,Z4023,Z845,Z845⟩,(R Z1528 u90 90),(R (R Z2222 u105 105) u123 123),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2977 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4047,Z903,Z903⟩,Z1552,Z2268⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z4147,Z1048,Z1048⟩,(R u65 Z1673 65),Z2411⟩,⟨⟨Z562,Z3690,Z562,Z562⟩,(R u57 (R u26 Z1226 26) 57),Z1841,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z721 71),Z3969,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1423 u90 90),Z2011,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z3197 122),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4081,Z935,Z935⟩,Z1572,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z386 1),Z3443,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1089 70),Z1731,Z2431⟩,⟨⟨Z609,Z3854,Z609,Z609⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1880,Z2639⟩,⟨⟨Z760,Z3989,Z760,Z760⟩,(R Z1478 u125 125),(R Z2061 u120 120),(R u56 (R u54 Z2764 54) 56)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨(R Z975 u148 148),Z4100,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1611 u64 64) u160 160),(R u42 Z2341 42)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3519,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u7 Z1130 7),Z1775,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3926,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1373 u123 123),(R u54 (R u6 Z1921 6) 54),Z2656⟩,⟨⟨(R u1 Z798 1),Z4009,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1496,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2817⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3315 u120 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,(R Z4129 u43 43),Z1001,Z1001⟩,Z1633,(R Z2378 u106 106)⟩,⟨⟨Z516,Z3611,Z516,Z516⟩,(R u56 Z1172 56),Z1806,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z679 70),Z3951,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1390 26),(R u7 Z1973 7),Z2683⟩,⟨⟨(R u26 Z856 26),Z4027,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1533 u90 90),(R u42 Z2236 42),(R Z2854 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u56 (R u54 Z2862 54) 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z872,Z4034,Z872,Z872⟩,Z1538,Z2241⟩,⟨⟨(R u71 Z301 71),Z3320,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,Z4134,Z1022,Z1022⟩,Z1638,Z2385⟩,⟨⟨Z527,Z3642,Z527,Z527⟩,Z1184,(R Z1825 u164 164),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z694 7),Z3956,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1395,(R u71 Z1988 71),(R Z2694 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z3091 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4068,Z913,Z913⟩,Z1560,Z2276⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4153,Z1057,Z1057⟩,Z1696,Z2416⟩,⟨⟨Z576,Z3752,Z576,Z576⟩,(R u57 Z1235 57),Z1847,Z2594⟩,⟨⟨(R u71 Z730 71),Z3976,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1430,Z2022,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3231,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z947,Z4087,Z947,Z947⟩,Z1579,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3471,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1105 u118 118),(R Z1745 u106 106),Z2436⟩,⟨⟨Z618,Z3901,Z618,Z618⟩,Z1339,Z1889,(R Z2645 u123 123)⟩,⟨⟨Z775,(R Z3996 u43 43),Z775,Z775⟩,Z1483,(R u57 (R u42 Z2074 42) 57),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3294,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z983,Z4106,Z983,Z983⟩,Z1617,(R u42 Z2348 42)⟩,⟨⟨Z486,Z3546,Z486,Z486⟩,(R u71 Z1146 71),Z1784,Z2473⟩,⟨⟨(R u6 Z653 6),Z3938,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1378 26),(R u70 Z1938 70),Z2662⟩,⟨⟨(R u1 Z808 1),Z4014,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1509,Z2203,Z2823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u56 Z2884 56) u64 64) u184 184),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z892 u90 90),Z4039,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1543,Z2255⟩,⟨⟨(R u71 Z309 71),Z3327,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z4139,Z1034,Z1034⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨(R Z551 u140 140),Z3649,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1200,Z1830,Z2511⟩,⟨⟨(R u7 Z701 7),Z3962,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1409,(R u71 Z1997 71),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3095,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4072,Z924,Z924⟩,Z1564,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4159,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1705,Z2421⟩,⟨⟨Z580,Z3767,Z580,Z580⟩,(R u26 Z1277 26),Z1851,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z745,Z3980,Z745,Z745⟩,(R (R Z1453 u61 61) u157 157),Z2033,(R u56 (R u54 Z2756 54) 56)⟩⟩,⟨⟨⟨Z190,(R (R (R Z3236 u59 59) u64 64) u191 191),Z190,Z190⟩,⟨Z952,(R Z4092 u43 43),Z952,Z952⟩,Z1586,Z2332⟩,⟨⟨(R u42 Z428 42),Z3491,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1118 7),Z1758,Z2442⟩,⟨⟨(R Z627 u69 69),Z3910,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1347 u59 59) u155 155),(R Z1900 u69 69),Z2649⟩,⟨⟨Z784,Z4000,Z784,Z784⟩,(R u26 Z1487 26),(R u42 Z2122 42),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3302,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4111,Z990,Z990⟩,Z1623,Z2359⟩,⟨⟨Z503,Z3599,Z503,Z503⟩,(R u71 Z1153 71),Z1795,Z2481⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1382,(R u70 Z1949 70),(R u56 Z2666 56)⟩,⟨⟨(R u65 Z824 65),Z4019,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R (R Z2219 u105 105) u123 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4043,Z898,Z898⟩,Z1547,Z2259⟩,⟨⟨(R u71 Z313 71),Z3353,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z4144,Z1041,Z1041⟩,(R u1 Z1656 1),(R Z2408 u43 43)⟩,⟨⟨Z558,Z3666,Z558,Z558⟩,(R u57 (R u26 Z1220 26) 57),Z1835,Z2551⟩,⟨⟨(R u71 Z714 71),Z3966,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1419,(R u71 Z2003 71),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u54 Z3178 54),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z4077,Z929,Z929⟩,Z1569,Z2306⟩,⟨⟨(R u1 Z379 1),Z3425,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4166,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1720,Z2427⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R Z1874 u5 5),Z2626⟩,⟨⟨Z752,Z3986,Z752,Z752⟩,Z1468,Z2048,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3257,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z964,Z4096,Z964,Z964⟩,Z1595,(R u42 Z2336 42)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3501,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u7 Z1126 7),(R Z1772 u43 43),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),(R Z3920 u43 43),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1912 6),(R u56 Z2653 56)⟩,⟨⟨Z790,Z4004,Z790,Z790⟩,(R u26 Z1492 26),(R u42 Z2132 42),(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3311 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,(R Z4125 u43 43),Z998,Z998⟩,Z1628,Z2371⟩,⟨⟨Z510,Z3608,Z510,Z510⟩,Z1163,Z1800,Z2485⟩,⟨⟨(R u70 Z674 70),Z3946,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1387 26),(R u7 Z1965 7),Z2677⟩,⟨⟨(R u26 Z847 26),Z4024,(R u26 Z847 26),(R u26 Z847 26)⟩,(R Z1529 u90 90),Z2223,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4063,Z905,Z905⟩,Z1553,Z2269⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z4148,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,(R u57 Z1229 57),Z1842,(R u122 Z2582 122)⟩,⟨⟨(R u71 Z723 71),Z3970,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1424 u90 90),Z2013,Z2742⟩⟩,⟨⟨⟨Z141,Z3200,Z141,Z141⟩,⟨Z937,Z4082,Z937,Z937⟩,Z1573,(R Z2324 u105 105)⟩,⟨⟨(R Z391 u137 137),Z3445,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1091 70),(R Z1741 u106 106),Z2432⟩,⟨⟨Z610,Z3866,Z610,Z610⟩,Z1322,Z1881,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z761,Z3990,Z761,Z761⟩,(R (R Z1479 u89 89) u125 125),(R Z2062 u120 120),(R u56 (R u54 Z2765 54) 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3261 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u148 148),Z4101,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1612 u64 64) u160 160),(R u42 Z2342 42)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3521,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R Z1132 u151 151),Z1777,Z2467⟩,⟨⟨(R u6 Z647 6),Z3928,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1923 6),(R u56 Z2658 56)⟩,⟨⟨(R u1 Z800 1),Z4010,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1497,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2818⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3316 u120 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,(R Z4130 u43 43),Z1002,Z1002⟩,Z1634,(R Z2380 u106 106)⟩,⟨⟨Z519,Z3613,Z519,Z519⟩,Z1174,(R Z1820 u164 164),(R u57 Z2493 57)⟩,⟨⟨Z682,Z3952,Z682,Z682⟩,(R u26 Z1391 26),(R u7 Z1974 7),Z2687⟩,⟨⟨Z858,Z4029,Z858,Z858⟩,Z1534,(R u42 Z2237 42),(R Z2855 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 (R u54 Z2863 54) 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z4035,Z875,Z875⟩,Z1539,Z2242⟩,⟨⟨(R u71 Z302 71),Z3321,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4135,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,Z2386⟩,⟨⟨Z532,Z3644,Z532,Z532⟩,Z1190,Z1827,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z695 7),(R Z3959 u43 43),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R u71 Z1991 71),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 Z3092 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4069,Z916,Z916⟩,Z1561,Z2278⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4155,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u42 Z1698 42),Z2418⟩,⟨⟨Z577,Z3754,Z577,Z577⟩,(R u26 Z1272 26),Z1848,Z2610⟩,⟨⟨(R u71 Z732 71),Z3977,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1449 u157 157),(R u56 Z2023 56),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z187,Z187⟩,⟨Z949,Z4088,Z949,Z949⟩,Z1581,Z2329⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,Z1110,Z1746,Z2437⟩,⟨⟨Z619,Z3902,Z619,Z619⟩,(R (R Z1344 u59 59) u155 155),Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z777,Z3997,Z777,Z777⟩,Z1484,(R u57 Z2081 57),(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3296,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z984,Z4107,Z984,Z984⟩,Z1620,Z2353⟩,⟨⟨(R Z496 u43 43),Z3547,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1148 71),Z1786,Z2474⟩,⟨⟨(R Z656 u142 142),Z3939,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u26 Z1379 26),(R u70 Z1940 70),Z2663⟩,⟨⟨(R u1 Z811 1),Z4015,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1510,Z2205,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z895 u90 90),Z4040,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1544,Z2256⟩,⟨⟨(R u71 Z310 71),Z3328,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z4140,Z1035,Z1035⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨(R Z552 u140 140),Z3651,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1212 u120 120),Z1831,Z2541⟩,⟨⟨(R u7 Z703 7),Z3963,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R u71 Z1999 71),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4074,Z925,Z925⟩,Z1565,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4160,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1707 42),Z2422⟩,⟨⟨Z590,Z3773,Z590,Z590⟩,(R u26 Z1283 26),Z1852,(R Z2617 u179 179)⟩,⟨⟨Z746,Z3981,Z746,Z746⟩,(R (R Z1454 u61 61) u157 157),Z2038,(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4093,Z957,Z957⟩,Z1587,Z2333⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3495,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u7 Z1120 7),(R Z1768 u43 43),Z2444⟩,⟨⟨(R Z628 u69 69),Z3912,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1348 u59 59) u155 155),(R Z1901 u69 69),Z2650⟩,⟨⟨Z786,Z4001,Z786,Z786⟩,(R u26 Z1488 26),(R u42 Z2124 42),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3303,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z4112,Z992,Z992⟩,Z1624,Z2363⟩,⟨⟨Z504,Z3602,Z504,Z504⟩,(R u71 Z1155 71),Z1797,Z2482⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,(R Z1952 u118 118),Z2667⟩,⟨⟨(R u65 Z830 65),Z4020,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R (R Z2220 u105 105) u123 123),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z4045,Z900,Z900⟩,Z1549,Z2266⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3355,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z4145,Z1043,Z1043⟩,(R Z1661 u161 161),Z2409⟩,⟨⟨Z559,Z3670,Z559,Z559⟩,(R u57 (R u26 Z1223 26) 57),Z1837,(R u54 Z2560 54)⟩,⟨⟨(R u71 Z717 71),Z3967,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1420,(R u71 Z2004 71),Z2712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4078,Z931,Z931⟩,Z1570,Z2311⟩,⟨⟨(R u1 Z383 1),Z3427,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4167,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1722,Z2429⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R Z1875 u5 5),Z2627⟩,⟨⟨Z755,Z3987,Z755,Z755⟩,(R (R Z1476 u89 89) u125 125),Z2059,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3258 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z972 u148 148),Z4097,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2339⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3505,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u7 Z1127 7),Z1773,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z641 6),Z3922,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1371 u89 89) u123 123),(R u54 (R u6 Z1915 6) 54),(R u56 Z2654 56)⟩,⟨⟨Z792,Z4005,Z792,Z792⟩,(R u26 Z1493 26),(R u42 Z2135 42),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3312 u120 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,(R Z4126 u43 43),Z999,Z999⟩,Z1629,(R Z2376 u106 106)⟩,⟨⟨Z512,Z3609,Z512,Z512⟩,Z1168,Z1803,Z2486⟩,⟨⟨(R u70 Z676 70),Z3949,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1388 26),(R u7 Z1967 7),Z2681⟩,⟨⟨Z849,Z4025,Z849,Z849⟩,(R Z1530 u90 90),(R u42 Z2234 42),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z4064,Z907,Z907⟩,Z1555,(R Z2270 u106 106)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z4150,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2413⟩,⟨⟨Z569,Z3746,Z569,Z569⟩,(R u57 Z1231 57),Z1844,Z2583⟩,⟨⟨(R u71 Z726 71),Z3973,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1425 u90 90),Z2016,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨Z161,(R u122 Z3203 122),Z161,Z161⟩,⟨Z939,Z4083,Z939,Z939⟩,Z1575,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3446,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),Z1742,Z2433⟩,⟨⟨Z612,Z3868,Z612,Z612⟩,Z1327,Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z763,Z3991,Z763,Z763⟩,(R (R Z1480 u89 89) u125 125),(R Z2063 u120 120),(R u56 (R u54 Z2766 54) 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3263 u123 123) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u148 148),(R Z4103 u43 43),(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2343⟩,⟨⟨Z474,Z3522,Z474,Z474⟩,(R u71 Z1139 71),Z1778,Z2468⟩,⟨⟨(R u6 Z648 6),Z3930,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1375,(R u54 (R u6 Z1924 6) 54),(R u56 Z2659 56)⟩,⟨⟨(R u1 Z802 1),Z4011,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1499 26),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2819⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,(R Z4131 u43 43),Z1003,Z1003⟩,Z1635,(R Z2381 u106 106)⟩,⟨⟨Z521,Z3632,Z521,Z521⟩,(R u56 Z1176 56),(R Z1821 u164 164),(R u57 Z2496 57)⟩,⟨⟨Z686,Z3953,Z686,Z686⟩,Z1392,(R u7 Z1976 7),Z2688⟩,⟨⟨(R u26 Z860 26),Z4030,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1535,(R u42 Z2238 42),(R Z2856 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
