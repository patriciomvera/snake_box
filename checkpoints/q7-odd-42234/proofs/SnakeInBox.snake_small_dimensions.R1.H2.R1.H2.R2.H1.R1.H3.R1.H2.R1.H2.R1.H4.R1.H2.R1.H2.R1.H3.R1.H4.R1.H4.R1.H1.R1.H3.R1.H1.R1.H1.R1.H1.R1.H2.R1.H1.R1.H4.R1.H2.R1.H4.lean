import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2441140 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 126454038577176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630403) (lf 13134568226422340206628)) (node (node (lf 647175) (lf 3424585) (lf 647175) (lf 647175)) (node (lf 1417261) (lf 128657491050586) (lf 1417261) (lf 1417261)) (lf 128107132035269) (lf 61030211084387)) (node (node (lf 10256777031044682629126) (lf 3252619) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 17114718415)) (node (node (lf 2214846487) (lf 10200743943) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 122060489179290) (lf 140754603065534))) (node (node (node (lf 873787397950718084) (lf 3457325) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419427) (lf 139649252048936) (lf 11745419427) (lf 11745419427)) (lf 125908377182403) (lf 61029808136231)) (node (node (lf 139273) (lf 3539285) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 138555109113976) (lf 12685025453) (lf 12685025453)) (lf 12175328519692063703115) (lf 129758144315562)) (node (node (lf 10330428896601853558792) (lf 3539325) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12752191638) (lf 1794243) (lf 17248919785)) (node (node (lf 12819095703) (lf 15301640199) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 1826911) (lf 3326211))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582280) (lf 125356808634426) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 56630687899719) (lf 57731273498665)) (node (node (lf 10403094675) (lf 3309923) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 7315497035) (lf 15906726061)) (node (node (lf 50031738707987) (lf 10200743941) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 1540282755446259734) (lf 25233924152)) (node (node (lf 2617548835) (lf 12080021521) (lf 2617548835) (lf 2617548835)) (lf 8523341855) (lf 69825364418591) (lf 3293453))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 119860995244116) (lf 58827831894059) (lf 58827831894059)) (lf 8486466157489704943750) (lf 15638257833)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (lf 797232803100295312) (lf 5302214727) (lf 61030076833871)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 34638576115739) (lf 136903762043033) (lf 140754468831420)) (node (node (lf 55528894275619) (lf 15704342545) (lf 55528894275619) (lf 55528894275619)) (lf 1441185969646010416) (lf 6913040483) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 130307766132933)) (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (lf 7969930299079227113608) (lf 59930564976683)) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (lf 103916265447573) (lf 12396576851988690042896) (lf 131407411994799)) (node (node (lf 4228112411) (lf 12080021511) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 745501) (lf 17249067261))) (node (node (node (lf 303109) (lf 3260721) (lf 303109) (lf 303109)) (node (lf 8486285992611741450374) (lf 117659824472116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125908377247941) (lf 13208337187768711561254)) (node (node (lf 1187977) (lf 3473751) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 129206375243971) (lf 59930565189709)) (node (node (lf 119307817394327) (lf 3441023) (lf 119307817394327) (lf 119307817394327)) (lf 1515577) (lf 5704818709) (lf 17248886961)) (node (node (lf 1318945) (lf 15704342535) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 6376087583) (lf 3482023))) (node (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 138550948364346) (lf 101716705222823) (lf 101716705222823)) (lf 56630687948871) (lf 66527500738633)) (node (node (lf 1269907) (lf 3457381) (lf 1269907) (lf 1269907)) (lf 11745452199) (lf 893005) (lf 139104127639757)) (node (node (lf 102815008792731) (lf 12080021509) (lf 102815008792731) (lf 102815008792731)) (lf 16711622809) (lf 122610110881991) (lf 141303956185273)) (node (node (lf 2886000675) (lf 13422362641) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 140202699612367) (lf 3244303))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318609451) (lf 136353669906516) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 44535120437257) (lf 16712016101)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 7449731143) (lf 69826438291535)) (node (node (lf 4093878293) (lf 15704342533) (lf 4093878293) (lf 4093878293)) (lf 11584834534455803985946) (lf 136903761928345) (lf 2089087)) (node (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 1441184869865881632) (lf 7181492323) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 10846892702916925472774) (lf 116559507521576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 55530505183301) (lf 129757943210148)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 139653278580836) (lf 7315234853) (lf 7315234853)) (lf 8560262142083443753096) (lf 13355938164705535279146)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 103366442524820) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 6375858207) (lf 13422362631) (lf 6375858207) (lf 6375858207)) (lf 4094074909) (lf 696397) (lf 3162371))) (node (node (node (lf 1351813) (lf 3227955) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 128654940913716) (lf 57727649128487) (lf 57727649128487)) (lf 8412670172895966150788) (lf 130857454854342)) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 129207314768067) (lf 68726792429645)) (node (node (lf 7969714099905612644488) (lf 57349) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 14295802005) (lf 1153052362329948336)) (node (node (lf 270367) (lf 16912449543) (lf 270367) (lf 270367)) (lf 1135011022429913244) (lf 8523604047) (lf 3178761))) (node (node (node (lf 6198790635083801870468) (lf 3309887) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 119860189937736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 118211393167559) (lf 13282196222757367775272)) (node (node (lf 46732801122323) (lf 3408231) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 14027432133) (lf 15906676909)) (node (node (lf 120407194820755) (lf 13422362629) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 14430036119) (lf 140754200363192)) (node (node (lf 87650737709102135901454371) (lf 14362001425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 1144036915530088654) (lf 3490067))) (node (node (node (lf 1417373) (lf 3293509) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 125358687682646) (lf 129205167038635) (lf 129205167038635)) (lf 12101532526851584983048) (lf 136904835899561)) (node (node (lf 7822230218758660702340) (lf 3309935) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 31339638579221) (lf 14966989007) (lf 13503584176538181550126)) (node (node (lf 10537361557) (lf 16912449541) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 1117012018962432152) (lf 210015244501054)) (node (node (lf 99517145063587) (lf 92369177608216) (lf 99517145063587) (lf 99517145063587)) (lf 6644342851) (lf 7181459491) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 127004935774371) (lf 126455112319016) (lf 127004935774371) (lf 127004935774371)) (lf 97926681079912863791333380) (lf 1892455)) (node (node (lf 1695903) (lf 3391829) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 139653412798566) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 131407546245291)) (node (node (lf 31338296188951) (lf 3416479) (lf 31338296188951) (lf 31338296188951)) (lf 12819308711) (lf 1745043) (lf 16040960209)) (node (node (lf 14966595743) (lf 14362001415) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 1024029) (lf 3227907))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 109963645616186) (lf 57727649128457) (lf 57727649128457)) (lf 47833655337027) (lf 130857387475110)) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 1053962173398212802) (lf 13429788191944442740780)) (node (node (lf 7969822190145161560200) (lf 139269) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 188022797295686) (lf 24831082546)) (node (node (lf 88521357631641) (lf 10200743953) (lf 88521357631641) (lf 88521357631641)) (lf 4228341807) (lf 52232909938719) (lf 3178765))) (node (node (node (lf 368657) (lf 3440961) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 127008023044291) (lf 128108608659657)) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 1695823) (lf 139104127590573)) (node (node (lf 981871590655615122) (lf 14362001413) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064487979) (lf 136903762043093) (lf 8389500989)) (node (node (lf 93469629776035) (lf 15301640209) (lf 93469629776035) (lf 93469629776035)) (lf 4228358193) (lf 778321) (lf 3227925))) (node (node (node (lf 253969) (lf 3260743) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 138552827412566) (lf 129205167022243) (lf 129205167022243)) (lf 128106595147973) (lf 15638012073)) (node (node (lf 47830836387863) (lf 3424627) (lf 47830836387863) (lf 47830836387863)) (lf 33538930286629) (lf 16040714443) (lf 16040943791)) (node (node (lf 12684861589) (lf 139271) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 1558297154224209946) (lf 141304358887615)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 59930162520101) (lf 3277083))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 128653061865496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1663171) (lf 13134550210374361710628)) (node (node (lf 385055) (lf 3457353) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 136354072559706) (lf 3288703019) (lf 3288703019)) (lf 128107668906181) (lf 61030211084363)) (node (node (lf 10268893331) (lf 3375481) (lf 10268893331) (lf 10268893331)) (lf 11363464594523139899412) (lf 1712209) (lf 17114718383)) (node (node (lf 4228128799) (lf 10201653272) (lf 4228128799) (lf 4228128799)) (lf 4094124061) (lf 745557) (lf 140754602934462))) (node (node (node (lf 1089541) (lf 3522861) (lf 1089541) (lf 1089541)) (node (lf 127005338427555) (lf 102266661453876) (lf 127005338427555) (lf 127005338427555)) (lf 117111747322053) (lf 13208364209916567371846)) (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 130857655943338)) (node (node (lf 10330428900450345598984) (lf 3359103) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12349390998) (lf 1794195) (lf 17248919761)) (node (node (lf 14966579351) (lf 15301927012) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 6376087639) (lf 3350935))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678565896) (lf 126456320278586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47834057990211) (lf 66527500755017)) (node (node (lf 1220755) (lf 3375461) (lf 1220755) (lf 1220755)) (lf 11879702695) (lf 663629) (lf 139104127639781)) (node (node (lf 10404224882845128286226) (lf 10201636888) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 1540282755446259734) (lf 206716307046456)) (node (node (lf 2885984291) (lf 12080783412) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 122610245099727) (lf 3326221))) (node (node (node (lf 9887797121271134814212) (lf 3391811) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 1646665) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 6375989323) (lf 61030076833839)) (node (node (lf 237595) (lf 15301910628) (lf 237595) (lf 237595)) (lf 32439015923739) (lf 136903762026697) (lf 17181941948)) (node (node (lf 29140078370853) (lf 15704662122) (lf 29140078370853) (lf 29140078370853)) (lf 1441185969646010400) (lf 7181475939) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 98967321215016) (lf 56627600613411) (lf 56627600613411)) (lf 55530505150531) (lf 128108474179749)) (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 128658162139236) (lf 4094042157) (lf 4094042157)) (lf 8560226109437932765320) (lf 61030076801067)) (node (node (lf 14429642899) (lf 3473785) (lf 14429642899) (lf 14429642899)) (lf 101716973625493) (lf 14027448525) (lf 140203773485263)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 8389353557) (lf 17249067257))) (node (node (node (lf 565253) (lf 3309873) (lf 565253) (lf 565253)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 7822338331541218279556) (lf 13208364209916567142438)) (node (node (lf 1319057) (lf 3490135) (lf 1319057) (lf 1319057)) (lf 1433647) (lf 129207314784459) (lf 59930565189677)) (node (node (lf 119309428007063) (lf 3473791) (lf 119309428007063) (lf 119309428007063)) (lf 3825639465) (lf 186922681532436) (lf 1153052362330144976)) (node (node (lf 2214846493) (lf 15704580202) (lf 2214846493) (lf 2214846493)) (lf 139100905971869) (lf 6376054863) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3309885) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 98530627489893313900199942) (lf 66527500738601)) (node (node (lf 1220629) (lf 3506533) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 14027432139) (lf 139104127639725)) (node (node (lf 102814874558611) (lf 12080685108) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 122610110881943) (lf 141303956054201)) (node (node (lf 3422871587) (lf 13422960712) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 140202699612319) (lf 3260687))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 138552693194836) (lf 129204361732267) (lf 129204361732267)) (lf 57729259970569) (lf 15638241481)) (node (node (lf 117110136316053) (lf 3342701) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 7449862223) (lf 69826438291503)) (node (node (lf 237589) (lf 15704563818) (lf 237589) (lf 237589)) (lf 11584825526706189451290) (lf 1117012018962530504) (lf 69826438225983)) (node (node (lf 88253503491431971867082756) (lf 16912621692) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1597507) (lf 6913024067) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253702) (lf 117659019165736) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 55531042054213) (lf 127558718357668)) (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 128658296356966) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 13355929156955920744490)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 101167217803412) (lf 1761493) (lf 9372022478413690945710)) (node (node (lf 86441664369572614550798358) (lf 13422878792) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107765) (lf 1024085) (lf 3187075))) (node (node (node (lf 1613957) (lf 3277107) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 8412670172896167501956) (lf 130857454854310)) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 981897982156300482) (lf 68726792429613)) (node (node (lf 7969822190145161576596) (lf 1105925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 118761551593620) (lf 1153052362061512880)) (node (node (lf 2214830105) (lf 16912539772) (lf 2214830105) (lf 2214830105)) (lf 1135011022429847708) (lf 8523603999) (lf 3211529))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486189767) (lf 13282196222757233557544)) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 15906513101) (lf 16980484301)) (node (node (lf 120409073901723) (lf 13422862408) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424494424216) (lf 122609976533143) (lf 140754200232120)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 17114325167) (lf 1004422578034032798) (lf 3522835))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 12101532530700077023240) (lf 128108474212521)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 33538661834789) (lf 16040730831) (lf 16040943847)) (node (node (lf 12684861595) (lf 16912523388) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 125905424130211) (lf 98966247473176) (lf 125905424130211) (lf 125905424130211)) (lf 5033746499) (lf 106993846205060452603936802) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 128654135607336) (lf 11745435815) (lf 11745435815)) (lf 117111478853827) (lf 61029942616163)) (node (node (lf 1695919) (lf 3424597) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 136355146301546) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 130857723322570)) (node (node (lf 18143619751945) (lf 3441021) (lf 18143619751945) (lf 18143619751945)) (lf 12416508055) (lf 1794263) (lf 17248936169)) (node (node (lf 10671579287) (lf 14362402902) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 8389304397) (lf 3252619))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 116560715481146) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56629748359235) (lf 1908841)) (node (node (lf 3422740499) (lf 3440993) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 1679437) (lf 15906726117)) (node (node (lf 1269787) (lf 1187845) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 1540282755446259734) (lf 2039929)) (node (node (lf 88521290514576) (lf 10201735192) (lf 88521290514576) (lf 88521290514576)) (lf 4228341791) (lf 69825364451407) (lf 3195149))) (node (node (node (lf 630801) (lf 3473729) (lf 630801) (lf 630801)) (node (lf 25841543503907) (lf 138551887888456) (lf 25841543503907) (lf 25841543503907)) (lf 127008023109831) (lf 128108608659625)) (node (node (lf 83417800140907063963435012) (lf 3342697) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 981886983952621714) (lf 14362386518) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064487963) (lf 119311441764505) (lf 208915598770236)) (node (node (lf 1351717) (lf 15302008932) (lf 1351717) (lf 1351717)) (lf 4228325409) (lf 778273) (lf 3277077))) (node (node (node (lf 385041) (lf 3342663) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 139652339056726) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013063) (lf 136904835670185)) (node (node (lf 10256524826167014998022) (lf 3473779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661720085) (lf 14966972615) (lf 17114718439)) (node (node (lf 846764701413228692) (lf 1187847) (lf 846764701413228692) (lf 846764701413228692)) (lf 104466155389082) (lf 14967070875) (lf 141304358756543)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 59930430971941) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3309861) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 136349643374616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 647199) (lf 3490121) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 138553095848026) (lf 3020251173) (lf 3020251173)) (lf 119310502109321) (lf 61030211084331)) (node (node (lf 10671562903) (lf 3408249) (lf 10671562903) (lf 10671562903)) (lf 11363464596172608667668) (lf 5436465225) (lf 140203773485287)) (node (node (lf 6375612447) (lf 11274616839) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 745549) (lf 140203706269886))) (node (node (node (lf 73733) (lf 3178801) (lf 73733) (lf 73733)) (node (lf 15503515811) (lf 109963242962996) (lf 15503515811) (lf 15503515811)) (lf 125907840344261) (lf 13208364209916567371814)) (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 139654889193596) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 1941613)) (node (node (lf 10330428900450345582600) (lf 3383707) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104465954029718) (lf 981902380739608722) (lf 17248919729)) (node (node (lf 14966841503) (lf 15435874311) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 6376087631) (lf 3416479))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 128655343566906) (lf 97318121824421) (lf 97318121824421)) (lf 56630151012419) (lf 66527500754985)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 630853) (lf 130307900350669)) (node (node (lf 10404368998033204142098) (lf 11274616837) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416524441) (lf 14967054551) (lf 206716307046456)) (node (node (lf 3422855203) (lf 12482723857) (lf 3422855203) (lf 3422855203)) (lf 69823216705567) (lf 140202699612375) (lf 3162383))) (node (node (node (lf 1286289) (lf 3424579) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 126458065109076) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453701) (lf 136904835915945)) (node (node (lf 117110136283283) (lf 3178861) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 7449731147) (lf 69826438324303)) (node (node (lf 2214830101) (lf 15435874309) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 119311307448473) (lf 16980476092)) (node (node (lf 55528357437477) (lf 16643981329) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 6778806339) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 102265856147496) (lf 56628003282983) (lf 56628003282983)) (lf 55531042021443) (lf 130307497435301)) (node (node (lf 1433745) (lf 3244363) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 136354743648356) (lf 7315267629) (lf 7315267629)) (lf 8560262138234951729288) (lf 13355938164705535475786)) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (lf 846777897163456660) (lf 14027448521) (lf 140203773485231)) (node (node (lf 4228112407) (lf 12482723847) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 8389353549) (lf 17249050873))) (node (node (node (lf 1122437) (lf 3162419) (lf 1122437) (lf 1122437)) (node (lf 26940786663461) (lf 125356405981236) (lf 26940786663461) (lf 26940786663461)) (lf 8412634141899923931268) (lf 13208364209366475784230)) (node (node (lf 1450129) (lf 3539287) (lf 1450129) (lf 1450129)) (lf 3288719403) (lf 129206509461699) (lf 68726792478797)) (node (node (lf 101715094446217) (lf 3506559) (lf 101715094446217) (lf 101715094446217)) (lf 3825639449) (lf 14564368581) (lf 1153052362330144944)) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (lf 851282596235411612) (lf 8523604055) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3162431) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 116561655005256) (lf 101716705222793) (lf 101716705222793)) (lf 98531217785703672605851654) (lf 57731139051561)) (node (node (lf 29138736029715) (lf 3539301) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 13758980293) (lf 16980484325)) (node (node (lf 120409073885339) (lf 12482723845) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 14967038151) (lf 136904835801273)) (node (node (lf 3422904355) (lf 14227767313) (lf 3422904355) (lf 3422904355)) (lf 17114325179) (lf 140202699579599) (lf 3293455))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 139652204838996) (lf 102815948431523) (lf 102815948431523)) (lf 12101532530700077023300) (lf 15638241449)) (node (node (lf 117110136348821) (lf 3211631) (lf 117110136348821) (lf 117110136348821)) (lf 11289668610479358230546) (lf 14027448523) (lf 13503516619794991923246)) (node (node (lf 499741) (lf 16643981317) (lf 499741) (lf 499741)) (lf 105016045559979) (lf 977398781112287384) (lf 210015244632158)) (node (node (lf 88255274378863047984037892) (lf 17046683665) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4765294659) (lf 6913024035) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 119858042454056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 55531042086981) (lf 129757741613220)) (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 136354877866086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979623499) (lf 13355938164155175485482)) (node (node (lf 31337759301653) (lf 3375485) (lf 31337759301653) (lf 31337759301653)) (lf 103366241058964) (lf 1794261) (lf 16040960233)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 696349) (lf 3195139))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 138550545711156) (lf 57727649128485) (lf 57727649128485)) (lf 1630279) (lf 127558852591782)) (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 1053955576194228418) (lf 13429720636300764741676)) (node (node (lf 7969822186296669536392) (lf 1089543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 1761367) (lf 1153051262549885104)) (node (node (lf 270365) (lf 17046683655) (lf 270365) (lf 270365)) (lf 1135011022027194524) (lf 52232909938767) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3375425) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 126457259802696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023060679) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 15906480325) (lf 16980484269)) (node (node (lf 120409073868947) (lf 14227767301) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 999917878962077846) (lf 136904768684216)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 17114325151) (lf 1144036915530088606) (lf 3178773))) (node (node (node (lf 1679533) (lf 3162439) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077006856) (lf 16712016073)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 13893198023) (lf 17114718443)) (node (node (lf 10805813397) (lf 17046683653) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 6376087627) (lf 1720444884026638398)) (node (node (lf 125905692565667) (lf 102264782405656) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 1876069) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 136350717116456) (lf 127005338443943) (lf 127005338443943)) (lf 125907571876035) (lf 61029942616135)) (node (node (lf 927837191354318982) (lf 3473749) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 138554169589866) (lf 15906218155) (lf 15906218155)) (lf 12175256455500821782594) (lf 130857723322538)) (node (node (lf 84626873552489231146975240) (lf 3473789) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819161239) (lf 1761475) (lf 16040927441)) (node (node (lf 12819095707) (lf 14630469639) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 8389304349) (lf 3260675))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 117660227125306) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 47834058006599) (lf 66527500755045)) (node (node (lf 10109040946669330530323) (lf 3490145) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 7449468967) (lf 5167996997) (lf 16980484331)) (node (node (lf 50031738724379) (lf 1089553) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 188022797295638) (lf 25233924200)) (node (node (lf 88521290481808) (lf 11274616849) (lf 88521290481808) (lf 88521290481808)) (lf 8523341883) (lf 69825364451359) (lf 3244301))) (node (node (node (lf 368669) (lf 3506497) (lf 368669) (lf 368669)) (node (lf 32438747504683) (lf 139651399532616) (lf 32438747504683) (lf 32438747504683)) (lf 7896134315035445444742) (lf 16712016103)) (node (node (lf 83418980732527781374738436) (lf 3359083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11215841098488869093392) (lf 6376005711) (lf 1957999)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 33539064422427) (lf 136903762043081) (lf 141304224653501)) (node (node (lf 29139809902627) (lf 15435874321) (lf 29139809902627) (lf 29139809902627)) (lf 4228259873) (lf 663585) (lf 3293461))) (node (node (node (lf 647185) (lf 3375433) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 125358956118106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614601) (lf 9150634525732254580904)) (node (node (lf 10256777027746147745798) (lf 3506547) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11363464596172608782372) (lf 16040714439) (lf 16040911055)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 122610245001371) (lf 140203773386943)) (node (node (lf 125906229469349) (lf 119856968712216) (lf 125906229469349) (lf 125906229469349)) (lf 1614019) (lf 57731139018789) (lf 3359011))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 138548666662936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734143692867) (lf 13134568226422339960868)) (node (node (lf 647215) (lf 3539273) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 139652607492186) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443769540) (lf 59930565173291)) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (lf 103916265447589) (lf 5436448841) (lf 131407411994831)) (node (node (lf 2080595991) (lf 11275395112) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 1024091) (lf 141304359002361))) (node (node (node (lf 172037) (lf 3211569) (lf 172037) (lf 172037)) (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (lf 125908377215173) (lf 108202919607636519910162470)) (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (lf 15906218149) (lf 120410282221763) (lf 68726792478821)) (node (node (lf 119307280507029) (lf 3408255) (lf 119307280507029) (lf 119307280507029)) (lf 12752044182) (lf 1744981) (lf 17248886993)) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 8523604059) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 136351925076026) (lf 128104447402149) (lf 128104447402149)) (lf 56630687883331) (lf 57731273269289)) (node (node (lf 1237139) (lf 3424613) (lf 1237139) (lf 1237139)) (lf 16040468655) (lf 7315497029) (lf 130307900350637)) (node (node (lf 10404369013426501156891) (lf 11275378728) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711622825) (lf 14564384919) (lf 141303956185305)) (node (node (lf 6644080675) (lf 12483436602) (lf 6644080675) (lf 6644080675)) (lf 11732696719070832476190) (lf 122610245099679) (lf 3211535))) (node (node (node (lf 1417361) (lf 3490115) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 128657088397396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 40136939708425) (lf 128108608430249)) (node (node (lf 99516339658901) (lf 3195245) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 6375989319) (lf 69826438324271)) (node (node (lf 270365) (lf 15436128358) (lf 270365) (lf 270365)) (lf 11584834534455804051482) (lf 136903762026649) (lf 140754468831420)) (node (node (lf 55528894308389) (lf 16644186232) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969377509408) (lf 6778806307) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 109962437656616) (lf 56628003266595) (lf 56628003266595)) (lf 46734412161093) (lf 129757943210180)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 138553766936676) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443769480) (lf 13355938164705535475754)) (node (node (lf 7895918115861830975622) (lf 3539321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366442524836) (lf 14027432137) (lf 140203773452495)) (node (node (lf 6375596055) (lf 12483354682) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 8389353501) (lf 141304291885304))) (node (node (node (lf 1220741) (lf 3195187) (lf 1220741) (lf 1220741)) (node (lf 22542605918217) (lf 126455917625396) (lf 22542605918217) (lf 22542605918217)) (lf 8412670170696942895236) (lf 128108608413863)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (lf 3288719399) (lf 129207314800843) (lf 68726792478765)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639541) (lf 14564368533) (lf 1071986469257216176)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913260) (lf 6376054815) (lf 3383707))) (node (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007083520195) (lf 66527500509225)) (node (node (lf 46730922074131) (lf 3359079) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 15906480331) (lf 15906676941)) (node (node (lf 102815008776339) (lf 12483338298) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 14967038103) (lf 140754200363224)) (node (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 140200551866543) (lf 140202699579551) (lf 3326223))) (node (node (node (lf 1679493) (lf 3260741) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 119861129461846) (lf 129204227498147) (lf 129204227498147)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 7822122132367603810436) (lf 3285391) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 14027448519) (lf 13503584176538449985582)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 105016045559963) (lf 1117012018962530456) (lf 210015244632126)) (node (node (lf 88255274414894044026257412) (lf 17046839422) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 5033730115) (lf 7181459523) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 11342766243) (lf 125355600674856) (lf 11342766243) (lf 11342766243)) (lf 97926090784102505085681668) (lf 1062977070777794724)) (node (node (lf 1433759) (lf 3375445) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 138553901154406) (lf 11879686315) (lf 11879686315)) (lf 58829174300739) (lf 131407546245323)) (node (node (lf 18143619768329) (lf 3391869) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163456660) (lf 1745091) (lf 17248936173)) (node (node (lf 12819112095) (lf 14228185172) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 1024077) (lf 3219847))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 139650057355316) (lf 57727112224777) (lf 57727112224777)) (lf 43435608825923) (lf 1071984270166769830)) (node (node (lf 3422724115) (lf 3375457) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 1053962173263995074) (lf 13429788191944845393964)) (node (node (lf 7969822190145161576584) (lf 1106053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 52232641372183) (lf 811059)) (node (node (lf 270361) (lf 17046757502) (lf 270361) (lf 270361)) (lf 1564735) (lf 69825364451415) (lf 3326217))) (node (node (node (lf 237585) (lf 3408193) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 128656283091016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007486173379) (lf 136904835916005)) (node (node (lf 46732801155093) (lf 3506535) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 1062963875027697860) (lf 139104127590605)) (node (node (lf 837756402579759250) (lf 14228168788) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399027) (lf 119311441764553) (lf 2072701)) (node (node (lf 11476983971) (lf 14630920282) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 1144036915261587614) (lf 3195157))) (node (node (node (lf 918828892453732484) (lf 3227975) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 136353804124246) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614661) (lf 16712016041)) (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 14966972619) (lf 16040943823)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 6107521051) (lf 141304358887647)) (node (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 11880144576919061954627) (lf 57731139264549) (lf 3244315)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (lf 125907840311491) (lf 61029808365639)) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 11879686309) (lf 139653681234026) (lf 11879686309) (lf 11879686309)) (lf 12175328513094859710530) (lf 1071986469458493610)) (node (node (lf 10330428900450345598996) (lf 3506557) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12752191654) (lf 1761427) (lf 17248936145)) (node (node (lf 14966579355) (lf 14630838362) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 12839492371139302883356) (lf 3293443))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 89464347826474012186542088) (lf 119859250413626) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630151028807) (lf 57731273498697)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 630859) (lf 15906726093)) (node (node (lf 50031738740763) (lf 1187973) (lf 50031738740763) (lf 50031738740763)) (lf 12416622761) (lf 188022327394326) (lf 206716307046456)) (node (node (lf 1335331) (lf 11275477032) (lf 1335331) (lf 1335331)) (lf 8523341871) (lf 69825364418639) (lf 3260685))) (node (node (node (lf 630813) (lf 3522881) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 8486466154191170060422) (lf 15638257865)) (node (node (lf 83418980840616371454885892) (lf 3391851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702697) (lf 7449747535) (lf 69826438324327)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 34638576115755) (lf 119311441666201) (lf 17181941996)) (node (node (lf 55528088969251) (lf 15436226662) (lf 55528088969251) (lf 55528088969251)) (lf 11806195463340117327904) (lf 193520355377184) (lf 3162391))) (node (node (node (lf 385031) (lf 3408201) (lf 385031) (lf 385031)) (node (lf 1053944579064430763) (lf 126458467762266) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013061) (lf 1925227)) (node (node (lf 10256777031044749778950) (lf 3539315) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 11363464596172608782356) (lf 16040845519) (lf 16040911023)) (node (node (lf 2214846491) (lf 1187975) (lf 2214846491) (lf 2214846491)) (lf 4094124085) (lf 14698504347) (lf 140754603065566)) (node (node (lf 125906229502117) (lf 125354526933016) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 13134568226422340206660) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2441140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1842001c00304751fb61d487608f9f110431144df83fa19b435d8610823304645ec896c89bb137426f47a381121e8c3e74247902a220c5c9411996e203d412381190fda2fba442c38b06cd1fb644287ed17222c641948111066e251410f896517d20edc3a3893b1266008c5e8894d070a164c4aa856300a625442208be70f5e248c5f18b3097cf00ac012885510fa0f9423882d70c7e095c0fe896097a30edc1e6897517c6248c3d78897172a25542c3851512b91fb63f68885865a25223f6c3290eaa2c643f6833712891fb631d802b004a2eac3328951110a2592123c0f516e2091c0db8027004a04943f687a9102a220c5c9894917a22f9c1c98bd0848f091c3a581b7004a009c09287eb0f4e21643f387af12460c841db83e317c625d43c383cd12e20e144a64247836e009401381250fda1ea440a87eb0f4e2164123894917fa2f42123c029004a2e4458c8343076e08243aa83e30c760df411f830f048e25125b8c95901ea2ffc5b84c0f876e2e425ffc93300460cb419b8949128a2c6410b8ab096e325645b8855912aa00ac0138025036e04943f48bf78f4a22642954b71981e25642898955182e0edc5fb89750b062dc44ae4bf781ea25646078c17031a0edc49c800112620efc080832117960d1c19387e312922514104879b17fe1f243d7808912462fdc6098c1112c9304e19389330046304a60bc51312aa009c01281b7024a1fac3d3885907c6164c5f3c37d17cd30561db8320982708945584c118dd21db2607cc09181b25542c98be898170d0c3aa4c098a262562603c1b7024930161d1876498071b3c03b48139212204a600cb5511852fde2dd8bf697ff00a40138025101e20d411d83d906092ff61c98be897f72f241824bf996c22c425fbc51b12b92d26015802916912fd6213860e97e719143a24bbf8da62efa5f7c3290056009419683371292251458c821f0ea2259431d867b12a222165f78441110a235a5f8c5e10c452fbe31d8209043e19ec338896512a225842208bed8bc218a25f5cb9512a92fa63c68970972f087c3194b93805600a40128b19068608243a8863b172e08fc5c9895097cf1d8c4b84be5879a0dda5f1c5ad0ee12f865e0881097bf17345eec70f0efd2f660db8bd897b711543184bd98676009c0128bd7824a2f563f787ab121a1d025e9cb55116d2f460148027004a04941828bcf978a1fa25b6c78116da1e0a5e6c2cf01392b6e56d892297970d0c3a94bc9978a215a5e3c5b10bbe137e26f876c972f00a4012863b0cf62e5a5e2c919106d2f0e33b8750978324644624bbf8daa01da5dec125177724345dcc8bf0fdd2ede5d6873e976b19d43a74bb3884e184a5d8c6df0c592ebe3d389068fe724443f94bad920e242442c4bab8cf62d6a5d4c77109d61dba5d3c37d0ec52e9604481450f8e1fd648987f4974719dc4a24ba18e822e7e5ab8770973b14e4274876c97371ebc491877097330e8c1bb4b97847e25125cac02b004e14aa5c9c471128a110410f896497230d0c1904b8f8f5220525c6c739171720d449288f48db31b6403b4b898df61e025c3c905170b246448b4b8396aa20d25c0c5590ea92dfe32e874e96fb1e944684b7b8b4e1dc25bcc029004a2dde590823e968b2d1440a4b758ee225d241fc7ad107d2dce1d3876496e317143c14b6f8df61dfa5b6c5cf0e0602725b5c83716d31e945b3c9050e812d964828919106e0c025b1c33f0645227e3d5889e96c314ac46488f311392d7e44f88bf10792d7648c889896b70d343aa4b5995c220ea5abc90316ab24944914b4f8bc22d3a5a9c62316a32c4c4814b4f805600a43018b4d95de1d0a5a5c43f0c452d262f08602968f220c5a2c8f312152d0e49187af1683240c3a040039272000c4988089042a1f2459fc90110152cf61b288418f5e210259dc93b12660f2c1e4809c9673197c37d8636966f0b8c59ac029004e0c02590cb2110292cce2138490910b11c43d5888496631e2c4ba4b2f889214e42758622965b229c48489289657115431a4877920221da594c5e90e712c9e22084708b6b16d42248538964b10d43114b2391062c863d4890b0e852c7e3d789030e852c7637d873296371d0c576caed106d2c661a18322962f11242f486e10c452076477881c962b0b8c1c582fc962724944674b118826180a587c5e10c012c3615682649617184c30884d50da201da584c6130c2213542154b0189fa2c02583c2790d452c1637986a29607178c353868c91bb245449288dc96030b4c04e4aff8f161dfa57ec5e30d292bee139837a95f3133c3af4af787a20f3c04e4af58f121e0a579c78915e31c043bf4aef918a2bb648c890495d723cc46a4abd957a0032574c1db0c292b9e3c4877e95cb1e243c04ae3886a1402570c7a911912b7e35e869a95bb172c2e4809c95b71ebc44b4ac1801a07a45604ad9874e1b2256bc69d0d460aa4267807695ab1e243b04ad38d7a1d92568c6f50d392b3e0ed81d8959b1e243af4acb8f8e2b2603187970f752b1e3c980d1158b1e440064ac3801a2b06031879112221ee2365c7890ec51b2636586c900ed2afe1c9875a957b02243ca89130f8d2aee3e3808895731e9c48d4ab791ea24944814ab587f61a6a559c345026d2ac628e851f00412abe22a8aad843e18d2555c5170a3203ac0108aa983e20c4a553c0eb0625) (q (ReplayFast.packedGroup 6 0x104c4e78c5913ce20dc3cb4c5d8f5e240c39e483786520cbc19d89c3154e26ea3cbc9e30bc6076c20286271396104c4e78c5913ce02b405487431206241c3d787a7119e22ec3cb824f0412189431486dd0dbe110423289ef13a6156c4dd877f0b4206dc2ef479793c6178c0ed84050c4e272c20989cf18b2279c3a189070f4e216448187af119e102462e86dd0dbe27bc3cb86290882274c2ad89bb0f020edc19f83cd1386271c0db837f07c51e5e36f89ef0dc61b740e0822b108620dc4bd893b067e08443c089c310120edc1e68797138e1e54171837f06ce003405a82fe98bb188c62dc4410a26274a62cc0ad015219dc62bc34704ad189e05780ad015219e439982510916095c36e8209086a0ca431388cf0f5e240c3a1834713cd31561978c5385c60dfc17e4c518cf2122a58ec0af015a1e2458e4c4f8f72018a626c3290e85312e19a87409893192420985fe988f0b9c5624c45876e0dd2621cb610bfd310629c852b086a10142454ac58f262b1261fc4410a7130f635287349877246c3d389070e8130e606b82fe986f022437687cd116a23c261acb590c012226488888887630fec2668430875f0ec403883ae8637074c18d83129867087c12a4c3189a613443074c298dfe088c3194af995f212ca001c45b0005309637f87329843019c03480af0db61cd260fc63b006200cc4a9864d0c26258a5e8c33116d3011c0924b4f94f615645364b3b967629543268a18967718fc3208a0e956313e42768732902b1c04286873281fb114c318400181fa25141238339004a00a455889510c9e1d0c48587a9102a08fc10480f50646091c00080fd128a2cec6108948956303f44a2824700022ac44a48b3b867200ac01480270e8224143d28837118a0c14180837d07261cdc4b887610d4a1b345e84ab181fa251412383390232250407a893b12663084558896516d225542b280eb0266197c60f86ff0dfa0274593c19706412ac61238119128224cc0118645169e2c9c4b0895501d6146428b831303ee00821ecc65f0c6503f608c8941068a091c1ec89511562256407a80fd18492c9e614874295632cec07a8ab087b32c9c4a48247023225041ec856512aa2e5444c87a5120a30be197874096f32bbc39e43d9964e252408c8941009e03d459d8137026a05d4123832f127606ec04c83d8967704641a28940964f091c08c8941167615945934b3b848e04644a0834b009e03d409a80eb164f25545ca88990f4a241439e811912820d2c5bc4aab920a1cf2000c24700022cec123800115562c9a558c93300462ac4616c217064530964b28c23843e0c8a555c24700020ca45558955172a22643d289050e7a2de631d82470232250407a893b00462d8c10f89650c7a25840fe831301ce2c2a555c001048e2aac59d4b7592522ebc39e488391e6220a555c24700022aac59340fd81fa190c5ba4aab865204644a0893300462aaa5bac8830f52242c39e4b3b86722512593c32f1291000612380011845000e37e86308003000c1238001129203d428989590e82240c48287af0f4a248c41b8b37129a0c841db83cd17c625d21eccb6b01ea2cea001c2470002252408c89410052009c0128345128a144c4ac87411206241448587af0f4a1ea44518923106e2054182839312e21e244ba85ad17c61db45938539031a0efc1ec864509d2000a593c24701ea00a4012873f1206241448587af0f4a1ea44918837102a2cdc11f894d04120c9c1db83cd16e900066128c21048e04644a080010e82241448587a50f5222644418b9512aa15944a880fd12ca091c07a83230412087c4a2864f16f103f601580250c862c9a000c119128203d4000893112b2156c4aa80fd06421f8c1db879b0f92091c49c89310e82240c48387af0f4e248c42c859312e21e244ba876f0ee213ac0c785db011230ae15983e698532e54613cb5d1209309661082470232250407a8321076e1d0448289070f4a1e9c44c8859172a25540758133062206a41be83e2984725545b4cb9516d22262610c1190682250260fcc1f12c2192c5bc82090c65307e4998023084e18c4309844f03ee14640104bfd86921d4a56dc34f0ea5091e4b6824715b604644a08ba317fa0ca43a94c1d84120c8a5f4c7af114614e25d1c3290ea12b6e123896d15b62fa41958ba297d30ca408c894117d21d5260dcb551229304e2b0875495b72524123896d06522b6c07a8b910cee304a60ccb130c51304e3a38119128203d449d8933004619d402a8137026a05d40cb81ba95b704644a087550ac22b6c4ac424792da091c08c894106921d443a98bfd97fa159c5f54c0d8dea2bfa123c96d023225041238be98ace3032123cc13048e25243aa878d17d1305e3d7892317c52cee59b894d16760c825f4c029004e25c41c98be916b20c12609c11906922502607c5ad17c62ffe596853897df24244534b31924a228a123cbef023225041a780f516621d4c2b38955172a22743d4824697fb22743d488c917d12cc65988bef15b603d46078be312461ebc4618be895b72cc408c8941069e03d460787550ace25545ca8adb17c52fbe4ac811912820d3c2b0875501ea2c641048bee96272c4c4614bef8c7600a40128677128a08fc40887a5118a2fa631d865d0cd22f665ec896497cf06a409b4bd9969225825e8c60512c12e4e0fe8b718cda) (ReplayFast.packedGroup 6 0x1a9c656cacd13d532a6220878b13c6178c45188cf0a72188c2d086dd0efd32762fa824f13c6178c05780ad0e961d3463987330c021b7446187af119e248c3d289ef0f363272235c9e3049e32a44e785671376178c2fa863b0c7e19344ef89bf0f3627bc2d68ca7195a1ebc3f388c30c0a11ac6578329180d32be05680a9186532b6451853d01ea087c655c3470645329e3538ca69953178c209852b113a1ea4464860516221a9c31d8ca793d61e346394ca58c922de45884ca386fa1d92650c34d0ea11eae4f185e3049e27ac03480670bea1b6c05780ad0c02230c3d788cf1246164c4e785630ab2272c4e98c9f0e8e1cbc3c587aa835f06bc2ef4c9f80d2019c2fa86db13c6178c05780ad18421cc432e86dd193b1f3c4ef4c9b815a02a41948c3299332de43004c9795de180255bc739156e1d0a637c63b0cba31bc4ef4c95844a18e2649c2250c69324619d8740991f2b344f74c8d877a322e0db83e298fb0cec3a1485f925e0f8c3d6c7ad10bd31be2208c698dbe188a3d5c6dd13de1e962d6876c849f278c0ed824f0f4a1fa442b87ab13ce31f463789bf03ce270c6348313061e032c1be83a313d632344dd8337154e03d46454c8d8ace320e2c989ce98d3178c0ed8c6f137e079c4e1806700ca320c0658c8d1376159c2b48127139e272c209864d0a5622743d488c90bfe0c3c352832118d20eca646c9bf1906032c0ed8337154e03d4187837d19170c841db81b7066e049411983de9907076c1894c7d8f56279c63e8c818686270a63ec1e718ef0d1c4df4c6f815a02a433b825695732ae44634c6d86860c3a62bc0ad0152315a3d5c24f0f4a24143d548c58c7a1cf244cc4410c5120b631d873c8fdf1b7c31247ab83b602b40548309137e1cf431d825706521d02184c64b0e79093e4f18917049e26fc63689e711320c243d589bb03ce270c1be864b06521d0c48387a710b2240c3d788cf0bc6321c4f583a3138e06dc1f183e9076e0ef411689ef0f121e0436e86fb0c4a277a3d5c1e70682270a184c24f137e22640f389c306120d044dd4309849e26fc0f389c303b60c5463689e7049e26fc325889906521d0c48687ab0fde032c1848c068f7310442ff4793881210e42384309849e26fc0f388990612278c63689e70c960ca43a1890d0f561fbc0658c7701ee241c3d3885903be079447b88c50bc608cc08b8c6f07ce1ce44f1893b013e0d5c176882d0f261ee44238c7d18ff05b41ce4c7d8bc61a9c1cb85ff098a018a63bc329154f06dc08f4899849e26fc0f389c303b60c3c0ed824f137e079c4e18899154e26ec63689e70c9631fa44ccc6d13ce0c2412789bf0c96079c4e181df03ca23dc462889913c6273c63d89cf0a6a076c2b785e312f624ec04f85930b2a27ac03187b90f261e441a08c77061e10341d1800d138e0bac39c4309849e26fc0f389c313a632041a089d3190231b412789bf03ce076c64189cf061231362c989ea8613076c462824f137e079c0f281df18da274c6408c83139e279c32589c313c6019449f8c4d061203bc0588c7b12f624ec04f8c7d081a00343c8879319131ee42ca806298fb178c2ff86a50ec931364f188c518da279c12789bf0c96076c0f381e513a6320464189cf18f626ec19489c312f624ec04f8c4d120e24343d387ab10b21fbc18a837d18fa0e8c06780d5138e06dc03183e307d21ee41dd82330f26048c3ef8100990726ec4e989bf13ce192c293855713963134483890d0f4e1eac42c87ef1905321e353875a9907011c19489c312f624ec0db81250246032c059831506fa0f8c0c681010fbe1e4c3ea816b01bd320644c8c811376157c2ad89cb139e104c6418c85819614aa641c0ab0152041c0974c81849e26fc63689e70c96079c4e181db061e31fe63a8c7d86fa31ba63dc5e30d5210542ff4c6f867a06dc3a28907121a1e9c3d588590fde0fa4119812498db093c4df81e71386231444c81db18de0d0c63b89cf0ac6272c3268c6c98f319743c6875098db278c2f185ff0d4a1a9c6364c778a5631d6065831298e702bc0568c3c98df093c4df81e71386077c0f281db12f624ec04f8065127e31bc4e585630ad2273c20a840d0b2a018c3dc87930f22003405880ef06860c4a638c97b1276027c06780d5158531be12789bf03ce270c0ed8413139e0d0c297831298db27ac635c78d0ebd31a6046808b07460f5c3c3875e98cf15742ac89cb0826273a631c6dd0c61317e0d980d3023d2b2e1db83268f2b244c3ca480b836e0fa22fecacb0111093e0ed824f13be02b405485fc8f3702bc056806900ce1bec58e86db0e5d189e147828907d117f6330821f04a1093e48b889903b6278c2f185fd0c4e093c3a589e70e7a240c3d788cf1246317c4e181e118c627bc36f822b12f602b4054809f0c4a188c10482510cf2272c21f876d0ede0aec0c880890f921e6c405821098cb1a5434784c10939318e3c489eb18c31a9c55f4c5f93c60cfc127c8c50bc602b4054824f04ae08243a3867913ce272c39e89030f5e233c31286df13de1e244f586a70b0e31244eb8515139d189e44c89e30bfa189c35286a70ebe27aa62cc2e3138e0f34193854b0f0520de06982fe8bfb076c05680a90c7618f431f85fd04ae279c4e5834d0ac615a44e189cf13761e5e06b852a8c4f23140ed89e30bc617fc20286271396))) (q (ReplayFast.packedGroup 6 0x93c4e789bb1396181406b8b13119a20fc17f4c598f16335a589c2e30e6e1b7437d87010e0634ac6358cef18b2277c35289db0412104c31f8b130c4934ae5678c5d0082010c6924c5d813a2bdc62e4acf931e2b3a62ec5cf0f0512d63c48acd0e2a1d4419486a50df61bd446a837d096a18fc2098ca90bfe2324479883b05fe035c1a389f0896b2b3436987030e021bd44a98993177e05cc25a8add8b062942296cc5d0df614b456e8acd0e2a34a43a7855914e631742968d2b15ba2b3469487150e9e15644ad8bbf074e28f41718563149e1d4419486a506fa18fc5ac834714252d660f38b59198934a62898a7696fb26bc04e4add8e061c0452f8997159f0274471c5cf07aa1e0a296c6fb0dea34ac46a87030e021b742968a67132e255c4e6899512aa299404e8acd02fa1a943698bbf02ba0e9c0b98a3b05c612d44718a60896b2b74201c581080612d2296c6fb0dea235428a852c91ab17842f18a928a5b1b7437d86f50e022b34696871505521a9462e87030a5a14cc28b851911aa2a544d389670ea2159c2b18021177e0ca45008a55074e09fc1a38b3b12ce0bbc1038a1903b2079c02382090c022f8411f48d59a721d442b188d512a634a44af48d58ac60aa43528bbf074e09fc46a8a3f1a620b8c220863f0e722df431148d591aa34a469a48d591f623cc46488d51a76189431182090882264c0108acf161d34ee1a38b3a9a731a944d7896f13ca26b44b68a9b150602745df817d02ba0e9c52382e311c71ce447d88f711e6246447188a50d1a1a3c2da849504be34e2296c6dd0dea1c0456687150d4a3174381840500662efc0ae83a70a5a1d3c4d789e5135a25b454d8a83148e0274171817d0e7223ec47988c911c61814346868f03d2126424a8d3984c217f23e2c9110f8934de1a387509a6b28e4171873896b32d6417e4d3387f612d2698ca830ac62942697c62316272c4c2ff4d2d805e05e45df4d2b98ba1bd437d8a8d12c62a245458a630bd22b3438a8bbf0e9e0e9c2ac8563148229c452982e3088234ac653c739194e14e2695c5a30a2a29f2694c4410c7e168c6874c5d8f121e2c55048a398ba228a693c2e305f934961e683269a471e1c3bf4c9f993e1d1a690c78b0e9d347e33a8b1e99bf02bc05484350882337a67cc56319f1226e484889a9a3b1c143bf48c79212231a68dc8ab117e24b43b64d1999de279a3f5c9090fd5345e68b892a998717843208cc2910324244404d1795d6188a67bc63d0c86276c4e5855719ed345636e869c9a2703141bb4b6f8f122dba688c4411a1f14e43118d0d95d622a258fc0af015225fc047848f0922106c23048cf963e233a685cb570ed9248e49187709a132dd43b64d07815e02b436e86df0e621af44f14d05879a0eb2681ccb70ed9229e48488a70a71340605780ad0d4a1a9c39786f313c533fe5c3873e99ef18ec3218cf699fb0edc18f4cfb8cae18ca67cc66f166533de4e58b33815e02a45994cf5886a14e2679c139137533c63358bf499df1b3405780ad0f1a19a439a4ced877a1dba292c01b003e1492675c6690ea133a62f186008f931f240444ce7888214fa5a9cb530e7933965c3873c99c719543074ce181121f2c47787e501f5248e58f892298ef02bc056863b18ed326e19e8c9b137d22f645f88bc99bf12244e54cdd8dea1e1246ec8dd0d1d333e05580a9069e159c6674cdb886a03d42a04cd98c861cf266bc3cd0f01335659888b699a7278c37a873099a318ec3a14ccf81d604e2666c78f0e61332e1c289c6999317a43114cc7876e1e02662c1e7161d330e0f3860295b7158456d4cc1815e02b43c68cbf8cba1cca65ec0af01521154331855d091d32ee06b8300997319dc4df4b7d96fa23da65bc929196724244694ca983ce0bf45ac8b10994f229448c88f6993f1e1c31d86410ea226fc3cd8351069a11ac4dd80d7138531de39987350df61b344ef863d13b531ce0f3830498df0cf444b4c419662240a44bc64f0e851ebe0458065019205623d5c08b12fe031c08747a7868204e23cdc0af015a1bd435e87308e8f278c2f1824f0e8e329c30088c30f5e233c3d385f5015e02b40548069127e1e2c3cd873313be1b7431184350882272c2b1848b07fa10c23d3c9ef13c61d1c12785e30bea02bc05685ad194e180446187af12461e9c39986dd0f491e9e05780ad00d2019c3c6876d0db61b743974747849e278c2f1874713de19d465989cb0c022c4c63747478e8e093c4f185e30f4e27ac353860111861ebc4678675193e272a3d3c747049e278c2f187a70c021ea6352875e8f4f230c3d786750cba272c65489de88d711ac33a889713c61e9c3d4878713d61a9c3d547a98f4e225c2358563139e093c4f185e30bea02bc05680a918e6180446188c90f5e1ea4467889d0a56101424584350f361ccc4ef86dd0c45225e31d87a70bea1e2c3cd875113be190463b47a788d6158c4e789ef0b5a1e9c05780ad0b2627ac3c687330dba1db23d3c0af0152248c49487af0f4e225c4538c40996318ec31f864d13be26fc657c347195d11ae23589ca993b3004300446b88d6093c4f185e3193a32c44f785ad1966180446187af1146248c29e80f5064232d61db87709967278c05780ad011e02343528ca70e8e197438987309963327412789e30f161d4432e89df19521ebc4618b0f0d4a) (q (ReplayFast.packedGroup 6 0x82445c97f004121e64be80208127024c010409181220082022c0450041010e0218020807f00fc0104035806a0082429c9330041025604a802080830104010406390a6018a006c85300191ede42987b6811322d4044479f916a1e7a3eec8b50fb91efe47787be8f4323bc3d0479d91de1e72437c8ef10f1219e477886e905323bc41447cd92021f323ccc9010f31200e48088028fc724043f147d992021f623dac9010f691f4648987d090cb244c47348639226222a40cc9131031200648988008faf244c3eb484d9222213240bc911102d201e48888068fbf24443ef48239212208a3fdc9090ff5218648c8ace87ef24641fb4843923222ba419c91910852086492882083a324940e8429590c20a5205ec86101791fc643087f08fa722fc3e947c3917e1f0a418c8bf11551f2e47987ca8e7323fc39c482f91fa1ce2411c8f90e71208647a87388ffb23ec39c45f3918217ca1fbc86307ed1fee43283f68fa7219c1fb42ed90660bb23e8c82f05d91f3641882ec852b208c14a47cb90420a520e8c7fd03a1064e3fd8192817b1f4c05e47c38fa202f2044c7cd01111efe3e5808880c71f0c03147bd8f7a018a3d0c7bf00c500363d0800c8f3f1e7c006479d8f3a00323ccc799001932a63268ca89a5f17846974d3d808a34f23c8c0290f212f362f08bcc9a3f158c68f4c5f865a317a610c0ad18412ec62f48bb09a77011469d4d5986a23562662c641198931de3c48c7685bb029416e40dd804e037206fc02701bd07be01481ee83d700a40f541ed805207b2080c039020103ee01c80fa81ff00e407f421180760842109c03b0425085601d8214889700f4225444d807a113220cc02b0831105e0158416809700940254049804a0122284c0a70a110136012804c81b7009c06d44d3815e134a3cdc7890f3532be3328cae88c30114230445d808a117222fc04508bd10be019842e80ab00fc02a4511815e1442078c02f01e103be01780ee81e700bc07942e1815a0b820dec0ab0379014601f805080a700fc0294b0d85062c32580c0451601043e020810e885700cc21542078062081a0ddc0ab037508a60218228886300cc218442d806610b2219c033086508160188204840700c4101420180620802699c4cd1a650ec601983b09b1719c43aa47918bc217ac2f6800d03da1e4448887fe9b1306dc19683e2965301d41da48f7923223dc5944d87895e1a6a6c2c4ff09e21cca279c72d09e61cd26c1c4af0e0e1a6a483c9291212241c4624d81895e14025e9cbd30bbd35fe48b87409afb30ec64348df96aa1db241ccb430f491f1e48488388f77246446f439b8b321b9404487c712261eec1cd86af0d5a018a6bdc4250c2d35e6362869b099a183a48bc917120935de0cf83769aeb1afc36080769ae709c41ba47c58f8a02226b8c29d04f933262208cc89adf140c2ef439b8eb60e6c1cc859700c535b62d987709ad705ac17f47c180c622d43e04d698b6e14e26b3c58714c1359616b82569ac7178453147958f2a0032438c8b510e121b6480886c9ac3224c435c91310d5357e21a85409abb013c0974d5b83ae0dd26acc04f0ad204da48bc919122e1d6a6abc6df0ed935562d38d089aa709e41ba4d518cf61d526a7c5c50f0935360d485de9a9719c43a84d4992521db26a3c4250c1d2b5e1bd837502e62b5a601c6c30d391b463688c0290eb244443a4d458c02181c2f284169a87087c18f48d39212234c3124d41844a0c9a69fc64308821cf462085409a7b117427784fd0e5d34ee1e58b009a570b3413e4ca18b56177c26d853898bb01cc03a83ac98b306941eb4bcd8c7a1cfc5a8862896db0c4c187817901dd2c261c28a448a5b2c24019861289a7134c28844b5896a14b402080431632262a2a2c677194114b669585450f162db41e9852c959f23dc39c452d8a8a34ac296454983e6184225ac51b096914b61ea809c896b15243c58acf0a5a12d44d18af78d9a1d7a25acd2b0a8a1e2c5b68d2b0a8a2bdc25a45499a5615143c586fb16de2dfc32e87810b9e152431b8b1380862f32567cd2b0a8a1e2c35e86f515aa1e04567836d15ee1a7c00c8af88a5b34ac3c58bb50a8a235458985590e9e1d8c25a863b0cee0df469c852d18b23172589c78b0f5234ac3c58bb50a8a12d45898d398e060f3c3c04b138a5a2c4c62e4d358cee34da695c5cd15e52c4e46a89a71326265c31f8b1299031c0c633c3d30f0112d63c58bb5096a1d8a5dac55d176931664c98c59130d2e2e3348616896b1e2c2a28acf0e021c0c2968acd0d9a1c543a8874f0652158428d84b48a5b0b8c69544b58e761d5c29686f50df60df425a8a8913fe2a2c06b85e90e722e2c17f44b58df612d45e7c58314fd2b3e1be85450f161dfc3c085cd0b9e319c3a8874f0ab215842ae834706520f4c567809d05c6264c4c389971306011c0db80d7024a2f3c17f4c678f1615143c0877f0b9a173c1be863b0cba19a433a867707a62b3c04e82e3134e264c4d189870bc231661958ca90a26265a589c41311931ce42ff8ae111f515163c5806500ce33bc3cd8acd0ec6276c1be8b13138e23243bf83ad0a8a2f2a464c6a513c6178c3c587150ea21d3c1948c67049e181446488f31076349c6404b138f161d8c1be8acd0d4a33bc4ed879b13c6178c1d189c318b21c543a8874f065215642b0855d18ce) (ReplayFast.packedGroup 6 0x24a4493892f0f8e2fbc41188330f5a349c17f85390a7a0d9c6c4802903ba02cc01e83f5027a3762711c1d3192618cc710c4fd08b9377e32b8630982f206c6d98c17146a2a8450f8db91549305e6ef8a371466305c5144e1b8c76355436f8655145d377e2fa8db305c6377c5518975136a288453d83330e8224144818bc510c22cc429c853d07ea0dfc62a82ff03b60774059879f1c3e386c54f85f30d86110430a842714b9387e36686109c3b061c2bc4e1b8bd2195454c4ddf9b66377c50e8db71c0f24a45d78c2e9bbf36cc6f58db712522ebc6ef8e171505377e4948baf1c2e24bc3d68ddf10662f14171852712da26b41de832b06fe362417f836706ca349c1f0813d0282070c0f182d901ba1f54700c817158a17bc1334deb85c63822691c4ef0a21206e6d985d106aa348c40d8a2d152237ac5468db7125e1eb41de837f1b1227fc2b3897f0ea537ae50b8db99b72385a40dc5d106aa348c6d9881b1c0236cc7038dea9c1f180455d86a91591381e6d98e07146e282c4a48989138228cc515864b1c1e1cf46aa89051206210c4308b3116aa0ba417585390a7a1dc4274818d07860d843e4857907e61e6270cc3c5078617f270bc3330e81381e6d98e0715462884706c93715da30ba703cb83143a305e6de8741077a305c481481b9b66206c6f5ca7b14262e0c514481b903637ac5434dd981ba1e743ed481b9bb2206c700ca351c02287a40dc3b7103628dc5058be31c1e24a44958bef104614e417482eb129226247038799138216242c287bd0f963832703c447087228bc6fe8a248f9707941c082db04be1f2a40dc3b705c6206c4108861106a249c3b889371441206e40d8e071441206e2f185e70bca0b8c1db8b8312ea26d449b832b06fe20d45e2884110ae0d9c1b283e102820b6416d87991036099a70ac56717f937666ec8a37141625244c489c1077a2f8c494892d125e2fbc45e87ad0a7a03d41908329130e03e40db85df19420f8c1f3838105b21f14261816d189d384e07a83209c2319745174e0f8bc638366ea8a309c1705045614dd985c637645108e071c1321846ef4e07930a251417185270bca179c1de837f17c624a4493892f0f8e20cc3d683671b1204f40a089f1158a159c3ea875301ba0ca417f4e058f2a37d63f080fa9bb30b8c6fa8dd89c071f643de4df59bea38065c18aa49bff19743a848f191e21bb26fec5631bf7198c3a74df9814e028c2ef4df58bc62e0c54f8dd58d7a1d7a691cdd51a4637326e0ca710b4629f24ebc9d70032005400b88aa9a47348c6f18dc11422289c53482e306661d0448288611bea1dfa6e0cdc10b0637de4ae899d13aa285454181e706661d046e989049a47348c6f1cde314c537ce20c800d10e5348e6f98a11144e29ac1718d231bb237d62f085e314ca1c145334df38b0628545158a8505c6348c6ec85e10bc629fc3828a809be315a45fe4def85c621826f6c58314dd37ae50a8b83145537566ea8dcc9bd337140a14de78f321fda3e5c6ab0f9537961a487509bab370c6d98dd514da298c5c18a109bab37546f1c58314f93786418892d1b6d37562c18dd49bbf249c6db4ddd90c2249a6edc7a90c0d376639c883f126d375e01e84e1089a003443d4dd59b662a1c5c18a149ba70b8c5e288610602349c2f285e701b203441c38ac50b22313a6e8c8610bc229ca6e7ca2b0b4628a26e6ca3b1b97160c51f4dc994da371e2c18a8697070ef449b8b830ee137163fa8aba9b87289c6e0c583145536fe5e385910bf936f619c8dbb865e282a6dcc90316aa36de1de8770926f0dfc49b4db39b6636d62d385ad14dd36ce53d85a3150d36c62c38a829b5f13c427d848e95af09e456b4dad970e321a6d5c19f02b136a62c38a869b4f2a443258a209b4b1b4403b8da3885218526d0c2cd05a207626cfc2230c71367613c8d750d39366e6ba869a9b3319ac3074d978cbe18c26cac091012a174a6c9c4fb08c11fbe2f487ee9b23286c50181b7066e0f8a6c6cd8d1b1f2a7c3538a909b1b2a7c4db8a9096b32354567c6a70bfd26de2f185fe9367025c2eb45d5806200bc18945d18baa02642e849af812a02442eb49ab8e361c8434d49a78346043a02ac0a900a9268e2c38a7c933f0a5c34e499b81d604ca4cbc587115525f600d897c932701cc0ab498f808a010c31c498b8c2a24460ea8910930f0d244f9498383ce2c524bfc34913fd25f6072897386260c44152820292bf158c49fc6630ea924de171832b1267079c17e49258ac624663378754853b1a6c14e86a2922706dc19b83e892230a64100490983ca2c3a480c64116b100864ad802091ff255c47f48fd92e623f247dc96f11f523e64bb88f891eb25ac47a48f392a623ca477c94b11dd239e4a188e69183259c46048bf92c622fa45ac947116922be4a788ae9157257c455409d927e0272445c93f111521e649e8878807f00b401f4035926a00d2429c02310a50156016805480a300b40284053805a014a025c0a1009501260508048809b0284026404b806e012a024c0370091013601b804c813b24dc04e40198032027200bc0170139005600a809c8043266c01048ff932e008247ec9b3004123ee4d7802091f326dc01048f593560082479c993004123be4c5802091cf260c01048c1934e008245fc9a3004122d64c38020915f263c01048ab933e)))) (q (q (ReplayFast.packedGroup 6 0x14f40e784e907ea37ea745c92f0f5a249c41989290f8e0dfc1de8985137a15cc6938ba31d223a2a17cc2f9078a1db4493883312522fbc74a8e9786520b8c1bf832d06ce27c40c387530ac214f45094e9585f20f143b68e93925e1eb45d1c37f070f06c41f142f98eda249c41982e305f20e1c3af8ba304be1af450d4e91870e0b8c1428ba3877a0d9217cc76d05f218ec5d18985137a15cc745c9290f8e3a3c49787ad124e20cc17183bd06fe37141f0836705fe021c414c0b5028a1fe441482dc85f316543b6857305f2249c41989290f8e25144de82e3077a0dfc1b38303016a05146fac7f90b221e8217cce8b06521db4493883312522fbc4a289bd05c60be41de832d06ce27c43a98561142614f473880b91be93a2e3b689290f8e3a3c7458ba71a4d3a3e17183891d1b036417f4e8b924e20cc49487c7118e26144a289bd05c615cc1de837f1b8a0bfc1b38365010e03440e181450fee1fe4401881d0f4207b463d82669b8b24bc3d68927106624a43e382e3077a0dfc1b3836505fe0f8405a8145055a3712744c019002a010a743c68f09821a52742c6bb1d013a0e02384749d0319543084e7f97c639f62898a789cf7178c354868e9cc3079c2f08cc50dd63982707c5e30dce383a73cc7411cef24144878bc510661eb40afc2e3077a0dfc0af4e7583ce192c58d8d269ce7079c3034e299c52091a715c92f0f5a249c41989290f8e0b8c1de837f1c5538a67148e6d8a2a29b2714c515142238a4722c5ad1c5b146c52f4ba585722e920afc2ff06ce0f846c483e3016a057c16c80dd0fb21f22714c2e30ae60ef41bf832b1c5a1dc26e9c0b51c51091e72282471b85261e4c387509b9322442844db98dce1dba4bfc6f30c61091e7228dc91c8a091c734897f066636e42d385b30b6229844ae899d13aa2a146e98a7d0e8224144818bc516aa39b455d8df71ce316542c88ac89bef0ccc6c8c2e31b21374e39d8df69b7336e4734497f8c3625fc6db85a70b6616c4530895d133a27545418dd314fa39b455d87c510d638bc4fe80d706620b8c2ed85950b22313c1c381e3060a20d441e8821113e2ee42958bd107e21062717c5611c5d39b61e1876f0dce39b26fdcabb01721e526e9c5a70bb639c40f389d5133a2574171833101ae374c18087e9106a2f444108a510bc215746fd8a7e9ce339944fe497f92fe39be5348e6b8b062a0a4bfc92912fe169c5308e6b14fa19a43f5874f0ac215744fe8a5101ae176c5e84e6b92521f1c49b497f92fe29845c18a7d1cd639b671a8a809cd724a43e3889b05c638bc2b089fd0662035c18081db1c4e14ac53f84050cae184a4bfcb83125e1eb41de837f1b1225fc2b0858313f125fe3a787530cd225fa734ca110b062852733c5a71b6d39962b08bfc9cc7192c491c3bd0672248a4c3c1b7130d39863018abb098e2b2272fc6b700c623aa72ec3bd06fe36244bf4e5b84ce20743ed4e59878a1dc272bc5590e9d39564ee89a50bf9394e3278a529ca306dc0914e4f8f522402726c5ef10c1392e106820b1579392628187309c8f342c39f4e458a26091a721c929175e39066de87409c7f184c30782a70401386e61885109c0b041c1904d91870e305e0f182fc90eb21d4434481b9112313a123c81b182e091c30dca6b0b062a12123cdc9048e36cc30d8a77142636e4514461b848e36cc30d8a0b146636dc4948baf06721d0230dcdb3048e364471a861b05c628545418a810666389c3a08a7f12062cc45aa8ded8a721db4631c43518c5186e6db8929175e186c3a083330b0628426f0cbe9120536466c88a331456386c71a8a309b230b8c6c8863b15061cf4482890310c22cc45aa85390eda187c32a8a7e9b2318ec6db8929175e1cf430dc58314d1091e6e482471bda297a123c6691b8636cc12382e314c21d44194834913fa035c6db892911361f1c2958301080a076c309424785c638d46d982471c4e186c52b874f0ad20ef41bf8be31c6e364230dc2e3088214e465388a91062220c49686cd0eda183c36e861b080a1cac281846c848f36cc6f08e250ea20ca4171873b0a7214f401e8435048e377c36e876d125224bc3e388230f5a0fd41de837f07c6349c17f8d890362071c0598e049c7b1e743f24e3b8ea20d242b64e258b06299260bc81b182e389451a8a79154a19a43a78567077a0dfc5038e3997c6362471bc7ad125d38966d98e25144229ec5438a3705c619a4195837f13da26d44ba874f0ace158c5048a5d036e011c71a8a9f1c6e1fac3e3882302462f4469385ef0be203dc06981e3158a16146274e37836e0dfc42c88bb1b12244c2ef83b907760b6c2c485850a0a17f271ac6c30ebd38966d98e25141628ac51483bd17c624a44978bef0f5a14e429e8e35138226244a4874f0ea2159c2b1832913e628940db80f9087a0f9c1f185890b0a0a2c16c85fc9c6b195c3378a2f08822892719c5e91a2138c633486109c4b36cc7128db7125e1eb41de837f1b1227ec2b38e2f8cd21d3a712c2e30a4e389450a83bd06560dfc5f18e2d9252249c49787c710661eb4715c2ff06ce36241f1815f016a05fc714c14501ba1f643fb4e2585c638944a28985077a0dfc5f18929124e24bc5f7882310661eb429c853d06ca0d9c6c483f5039e04fc0a08e049c4f17a436f8861124e1db2712c2e30a4e0ef4195837f17c6) (q (ReplayFast.packedGroup 6 0x144c5144ec78996144274dc385191538be4e180150032005c477468b848e1a2c6d4868b048e3a6c195868b048e38bc74dc5871429229e4948441114d38be3458247077a16642c3895d133a27547638741150638bc41a883f16aa248476587709c5f161c4ea899d12ba16647368527130629f471789fd1d9a1dc44938b85103938be2c38e9b122a2d545f18e2f14dd3a6e2c38527103939b62c3859314c11a2e74d868b1cd93b660c380b902893b5e0c6818302453b560c885ab15753b4e2f086410c053b463fa814491671e84459468b9d36091c1de868b0a2a2842764c5670ea5380e00b88b48d170cac3454c09816a037259ec01711f51a2e701857305c60e2c2cc868b103b1664171838b0eb6165c59e8c090ee224a4493892d0fd61f1c41988bd166a0bfc1b380b51bf22b2440e87bc981316b46048ec91d9f144c4e84ec98b5a16647658df78a26266240ecdf711261f64764468b923624543e3884116aa349c6c882ff06ce0d943b7877103ba02d415c85b3028a1fe440e82670d16208a764c085030e05fc06e85df0246011c2844e03865626544e689550ae6380c2cc8ec91d9b16c42d982e307163b2c48d89150f8e21045aa82ff06ce0d943b780cd17493b2e2d885b305c60e2c3ad8597167a2b243e08abb11d23b2c3b78929124e1f1c4198df706cd3b2e171838b0dce0ae41b286b5108a1f1c4c14b3d85c62cf2701c9cd12aa0b8c1c58e2d0b5a2f8c49487c717de364417f85991d86165c70180dc9d9338ac3b84ec785c60e2c4828903178a20cc5aa859906ce1dc42cb85b31bed3b162d6851314253b0e059853c9d831b7c54a4ebf8a0a177a694c5ad1a513af634382669d77009c012811902413ae621386169d6f041c09a4eb39a4e36440ee8ac29d6302e429e4df785c6364417f87a1016a1fe40a24b6b96d637da74dc593048d2cf66c88287167a20d2714c5e119512e762df8b9c930f13a429c42f98b7e2ffc6084247848e0be451b89871c2314545134987946a282c74d8a33077a2bdc516898706520cdc4f98de51cca1d4c51485690b5a2f8c512892917de14e42208e10930f261c75887711252231c71481df03ca1d7c46389c11312270c4a4894b0d4a1af45df8a3102ba178c63d85ff1046313c2068eb29d6b10542fe4eb385d62b12714c75f0d4a1af47144bb58bc628c24c3c64d144a2ed45148be3125e1eb45d389869d6316b475849878c76261c1f14e9b946a282c1de8e9b0c961cf44818b5517c63ac628d8a289d5f104c2384ead8cbe2f6a74dcdbd0e82240c5aa8be31d353aae2f385e50f2938a66748a309bb716b429e42f985c6091c71482f9143e2a946ed8a0706620ef46fa4ea9907a2ee441d888301ae011c2098bd10bba11d2753c1d704f5376e50f832b1bb53a663cc81870fee05126edca1f0ae6376c55083bd1d4e24dc5478e2f14f216b45f18929124e24bc41987ad17463a62753c83516aa2f8c752c51b14f1376e4f489b10e8224145e283bd07e30fc462a42f99c520be41234c5381b2034462787bd158a1ed4105804b047d0be617c8a2106560b8c6298ddb141237d61bf8dfa98a728846298aa313da26d44ba82e31bea29ec6ed8a0901ae0dfc1dc83bb036e0bfc41a883d178a2cc445e88571942244c2ca85910f8a38f616d8c4e9bb728846298aa306921d4c3a8856914ba376c0f386691521376e31d837f1a4e20ec57086691522104c6ed4df585c60dfc7328a0901ae06dc17f883d17722f445da8a5c98a727b44ba82e30ae60ccc3a08905121e2f1441987ad1d1e36441bf82ff01a237d46298ba3028a0d9a629c3330e8224145e282e313da26d44ba837f05fe035c0688c5503ba36444818b3107720eec28d8e9314f616ac29e853901f6110c71e42f985f2314c7528dbd14393a961958c529d3b028405282428be70acc15e823c87e31d044818b550ee216c42d9876f120a2f14747883316ba078c0ee81e700520b8c2c88e710f822aec43086e70dd60ae42f983f106ca0bec2954e939ce22aea629c2f918a63a742d6837f0ebe3a4c73a8ea38a3629da74ec5731b6e3a2e49487c71b223a3c1718b35125e1eb44938833175e0ef41bf8ba307c20d9c1b28d2705fe0b6411a81c301a21cf40a289ad0fee1fe43cc881d1d2e099a629c2e30ae626f44c28a1d077a0dfc74587410ede1dc448285b30b622f144198e8f05fe0d9c1b280d117490be617c832b18a5371623285de98a70be474e8dc51d461dac62988590ec60df42ed83e29d470be46e28c53125236da74fc4130c0d37166e281e71b6e16b474dc75f1d271b3428d8a709b8b37141e28e929b8b15cc74d85b11b893a7674e8e9f19d93a862f18a749d3f24a4629c7c718a53a7667682f91d3a16c42d98dc5877a24a43e38e8f03ce15cc3af892f0f5a0dfc1f180a31b8a1b344d04e9d8eda24bc3d68e9d078a2e8a700c591189e38044114e9d8ae60be43b68e9b9252249c419892f0f5a3a663e38e8f05c62cd41de837f170636241f08d2705fe0d9c1b282d905b6077406881450fee1fe440e82671d2e1e644c089a119d70d246754e978bde208a17cc2f91d2b16b4748c51b142537ee06b8d8917920bfa137c26f0d390be64c28945137a0b8c17c83bd06fe1dc44948927125e2fbc41987ad06ce0d946c482b913e23a2c1948e970ea6158450988230a72) (ReplayFast.packedGroup 6 0xb475b4f678cee251a7b2c32d11cd38a63348e2912c5065609c8135032a06ea7b1c65d12cd3d862c989569c53004c008800f0cba19dc33a88c1116a38a44a94f5f882a10345614f5d9c6625aa7adc7150f0133a60cc81ba8d8f07a467446c58d8e1b1403b4f5981d60c4236dc07300e21b6a7abc2d9057e17cc1ef81db1eab0df418a4f538a7e343668686289ea319d42484f4f880213bc2304f4d888e112455e4f4b87520eac03b4f4987f211827a3c37705360dea7a2c2b5039209927a1c37706f20b2c6b84f4183fa184279fc3930656079c79ec8c70f8e3cee3008f398e6e0bf279bc34316320c7c05f83cb021d3cd61e683749e6712f420b4f318bce0b944114ac183c22b02797c20919f90e661cc86b30eb53cb62f382e510c13cae1a1831e9e5300f45648f249e4f173438787849e4b139c0c88aba9e47087c1a382529e43033417382fe9e3f192c39f4f1d802e00640204f1b8b76304273ac3331ce93c6637986329e2f00bc01985329e2b10a46714f13814e028423a89c89e2316ec3b64f0f81ae312c576caed05fd3c360e381ec9e1714f4784cc410e813c1e06b81209e0321144948f009e0b048c781c7f111593c061b286850edd30e61968c3896bf2d7c2954c85880a321277fcae10ff93bf601b803b1342079c11f4efb81ae2f4236cc6d70db13be674e81e713b1103e207846c958f00f401c853e8d172b1c62742478d16091c2c98587144e14545154ef18cba1d52777c3371d993a962cc8597189d091e3458247146a1e347524ebd866e06dc1f34ea58d1628cc6de868b146628dc3a0890316aa0ef43b88be30b4e28a428d8a2a9d1717b410586249bb319645fa468b800a37643454e7f8b2629b26ecc59314da2dae28a8da88d1700141238aa50f1a1a2a41bc1b701b91a2e0028a211546385c4828bc50d1624dc548468b800a2a9441b800514422a8c70b8905178a240c1238a6d12ea0b8c199837f05fe03445b589ed0d1626d462a81dd03b61b341aa876518ba39fc6ec8a9e9cff1854308871b0cd62ad42154dd98b221ef441085ef0f3120de721800514422a8c29389b512ea20dc28a8513150e29ec1bf833305c630bc482890310422f145988c5505fe162429c81dd1d860fd46ec4e2b887214e241bc33306fe27b44da897505c6312c0db8905120624344878bc516622ee445e87ad18aa0bfc2ef83e31226033426183b9077608cc41b81230fc22aec65081009233073c75e481d8ad22462002c005103a38ac73bc593142138ae40e80050b0e39da40ec005103a0ef42c98587065638ac5f18dd29cb7184430a866f085538b633a87549c030cc461c4dd39c5a2982490c59313992076002838b05c6149c70085a70b660ef4490832b0b32207448d89150f8e210417f8dd306cd24862d385270662248440e4e438a2614546d94921866224843d68e9a9c03149c1de85871dde1dc268bc6e9087e345c6084df5865a37d26c8c135026e05d40dd40059b22091c002878d143d364600282471cb61e345358d910b4e390c5424d9186560ef41bf897113d226c417187711252249c49787c710661eb46c88e8f1a4e0bfc1b3836507c2077405a82d91c0124fe2b4893e9cb70b8c2938e7f1cb626c44b88a850b4e0ef41bf832b0ee224a4493892f0f8e20cc3d68d2705fe36441b283671de60f840ee813d02820b647454837866220dc6c88ac89d1703743ea8817158a39341334e7f8a4e15cc1de8e5b1dde39fa72dc2470f1a0012721c5ad1d49001612380051c0f1d5c3c7415f8d76183a002c0051c862874195815e8fbb2444350415f82be00147218a691cd600140af8e4314d228742b98e8a82bf0014293815f0b4e1f74778415f800a381c3ee8a1d15422a0c77a8ef9152a0cac4f289ad0a4e24bc3d68927106624a465987c705c636441de837f1746057c1b3836507c2349c17f8087027a05040ee8235045a03743f78e5a9df3287449487c706fe0cac5c18d27151a076c70fc6551c3d3bde54d85e315193bd649787ad1de70ef4776c37f1b111f760028929175e381c62585271dda285449787ad124e20cc49487c705c636f41de837f18aa0d9c1b283e105fe0a2409e8141055a0b7406e87dd10553bb677680049c0f15cc29380051c0e3bc650e8eef865638aa776c929175e385a002c0051b6d3bae02384709dd31b947754ecf8986177a762c221063d37de7748740800b00142d38df70a2a2a0a73bc515142937de00285ad1d8a3b3c6fb438985c60e226fbc5ad1bee0ccc70b85b10b66149c73b4eeb83ce192c7074ba58bce17942648ac287e30b8c17f836706ca03440c58ba4800b00141f88db69dd3243445e8df887e3169c4ce89d5142a298454183bd07e100160028db69ad71b0c3b24389871235aa002c5ad000a3a42708c4c9159100162d885b3000a3842773c43508e500162d68ea3000a146c4e840058b2216542d9857305c60ccc3458e17120a2f144198b37189e1fcc1de83f1000a0514772c37f06cd0fc61998e17120a2f141f84ee383ba0c02770c3351896035c4828bc506fe0bfa73cc6c30c2920de1718389106d37d61718df49c2327344ca8a69066639e25b5c3330e822bb4747468b86662daa123c2470d1638442c38a2a9c231a2c12385931c213b7e1c6875b050e0d9276ec505087a11ca76dc6b312113b361de8e9a9d97))) (q (ReplayFast.packedGroup 6 0x4a409780f5020a3dc46ed809d0b4225dc38183c90f093d9e7b28f8712c614fc5e68c1d81ea307275bc37d1d6e3d9c4bb83cd0f120c843c0878303463db27b3c011001e004c7da8f6711dd3da62db853c9ecf156c4ab8f6500260044007854711f61d0448787ad121a2ee44818b311ece03d47b18fdc9ecf01ac017802d06420edc1e58d8903763dfa7b1c0130022003c07a81071f8e239a7b0c6a712d53ade017803100da01ac18983b498a700bc0188c531fa538a6082809c98a73d940098011001e151c47d863b0e8a242c4418b8f120a2f145ae8bc11f0e258c2ad895718a6251c33c866112a6230420985e10bfe2c4414881e117ee034406b80d9099224f449a80231592313c3d98ac5009210ec2384c538c763e1c4b1893d126a004c0088023001e079c2a588f30cbe23046628ed3082a103434c82e705ca2b143cc8753060a0e3c1c887bc8ea73e1c4b1840d082a079c49e89350046035c7c88c53051a090a34ccf8712c6079c49e893500460c0460b80d718a5152e7c3896303ce24f449a802308262c4473987370bce1794264852b1d1a305c34545478022003c009855b12ae3d942a389770a96250c75b8fe10ad2256c4a98fd912ae004400780130baa23bc3c387510c761a644a782e306fe38a234cc787079a1a622a5c54712ee004400780130baa23bc2ad895702223d6c190859311fa1e1c7b087530f06152c2b64f618ea615744d387829eb70edc1e68df5129d151e008800f00261754477855b12ae3d6c47e8f610ea61d447b188e70a8e0c8419183b71ece23cc33d86631f953d9e0db80d71ed22f447b34f698fd621645d38d888a8f06dc06b8f650026004400780f5023e1f9c5988ddb0a8e00827b1c00f0022004c7b087510ea617544778f8712c6156c4ab802f005a3adc2b4812912b6254c097841301ea376c4528bc11ed13d86007801100263d6c3c688fc9eb73d842adc0130022003c2ad8f5b12ee3d8c3c68fdf932e23f27b1c7530ea2158c4a9851312b618ec0098011001e197446084411f0e258c2f085ad00260044007899711fa343c3af86df0d7a23d27adc013001e00442ad8fdf11ce144c4ad8f65132e23f43c385150ea61d4445585630b46254c7b188590ebe1d8c7e28f5a9ec72fbc61f8f629fab0f042fe4c158b6e1dc22adc013001e004447d855b11ce17544778f65006600b40db8fd50a26256c3a08903121a2cc445e8c1511fa145445585a30a72177c21a85031e2e15c4190848b076e3e9c1be8fe78eca1c843b14c159eca0e4c60a8fa69fab003c00980111faa3f9628980209fc73d947c389630e8a231432589671a86251a7eac0f50022003c0098f650e82240c5988fd48ab7004400780130baa23bc017802d1fc2156c4ad8c2f12062cc4094812f01ea3f567ea8b278b4614f2094c06b02522c9c0dd4fe180d600bc01681949fab14544554f658026004400783291faa23fc7b288fb0baa0cbc4774f658652004c008800f0baa23bc7b28fdf80d600bc016856703293ade2b08eb69fbb376c4ad4fdb9f0e258c31f85e106420c7c07a81070412256c2208f529fab00440078013065217544778fd5065622d27eacfd512de19dc19480130022003c3a8878d1fb3164c47e4fd7805a00c4791c6651e453f56194802f00623f527c5cfd11f153f561978fd38626252a7b9c02f005a0edc18e8f7307c93f4638585c90f093f3e0c181850ee13f363c2871b0f053f2e16782289f93004c008800f1ca2011c479856312ae3f1e0db80d7023d3e1e7c3896f006600c433486129f331d6c5c288569f2708241934f87802600440078f93116a3e1c7cc8033005e00c430a86a50d9a23f439f8905170a1d6c55f837d062a252a7e2c37d076e322a7e1c2e710c13f0608383529f0f0ca41998f869f27004400780131f8223bc1978f929f8300bc0188fbd867e0c4a7c9c013001e004401780311f7a0df418a88ef072623f43668f929f7b3ef43528f929f7f0aec15783e09f7b004c008800f1f261b346bf88fc9f77252c01780311ea93ee6209852a9f6f11042844fb5805e00c47bec3a306293d763c68b7e8d33004c008800f0f021e0c36e84ff0b421a647be809d11821c347ae469980da004404b819f06f61d7c34c827c982f0e3c60b4fb3871e0bf4144c28907c102f606880bc9f6319843194faf84ee0dea7d6c4e70c453df63878f7c9f5709dc1e7837a9f530e4c1f04e8d87223a327d3c741175a0f8a7d2c5bf087a14e25d2c93d126a008c3038ba50c0517de2fb873e9f4719943aa49978026004400789969d7f16ac75f4fa1977221727cfc2cd06f53e763d485fe9d53035c7544b5f83ce2d7a7cdc6e50f893e6601980310c76184a7c8c8690f62012c06b8416932f3e444cb4f978e823e56620853e9f2700cc018866d0c2d21263d088489f23004c008800f0b263e3e28a88fe89cb13947c6c3ef09393e2e13b809c9f1320844814f878baa252a5d1c3bb17453dc607a81071ee13e161e28d6c9f0705b47c0c16707c53dfe09789429efb1c4404e4f7b83d23de61c782fc9eef09dc34e4f758e8223ea58dcb1b05f9325e32581e7192e1cfa7b9c1a9025d3dc629e895a9edf06dc1f18859175e32427b6c7030e0202727b5c5e50bce2b12754c1e71d520c025afc41316be0c027b4c0130022003c32e86771182330c45a4eb7805e) (q (ReplayFast.packedGroup 6 0x259c0948f65005a00c41a9821f0cc2094416b880a913b0bbc06a8967025222744a3891b157d251e09480d512ce0bbc44e8f65002600440078baf1eea3e1c4b180130022003c7eb88b51e7e307c2b18f16913b3e1c4b180130022003c35286a711ea1bcc44e88a18cc22e5a44ec6f300da004c1a985130cba25fc319822705c21cbc69e847b1e2d00ce06b8f8712c63d940098011001e00cc1c78c51178a215c4828bf70d3322d4186c2db122500ce06b8f8712c60bbc08881291eca24f400980110046003c34c822b03ce0d4c019889d11422b8441f8301060a1cdc1be8391072623f44a38f8712c61814352878d0ec100ce06b80330a5508e6326841316c22d7a019cf6501ae3e1c4b1869903ce35bc42b87e902520bbc088822b06a603544b3893d126a004c0088023001e1054209840d11e60c34180883b15c200cc4ad8595189e32243a58997036e23f4092811f01ee2b143b1875f0bce0df435283e904721802644c69901aa259c09482ef022208ac1a98013001e00442c98f5d11f900ce3318033005a11542ae848c861b24f4011830d191135be7c38963127a008c5ae8bc506020c141c8852b128f10547b146999eca251c5fb8905121a2ee434c4bf7802600440078129068e23ec7b287408d33035c7c38963127a008c5ae8bc51ade3a347ab8bf681ab003c00980110252035419f88ef068e23ec1a288e70d32255c7c389631eca08ac462890516ba24345dc8bc501ae31446b78e8d17ee3e1c4b1893d00463d5e20a841315921ecc0268c069adf035c7c38963127a008c29584150826103418687b1189e01340d9812498a30e3c0f483048d333e1c4b180130022003c09480d5068e23ec462890316621454455869912a6144c4ad8ba5888221fe2d185388d33004c008800f1fca003c00980110a2a22ac09480d5068a239c0db8f8712c60d1c47d88c5121a22f44818b31006600b42d185390bbe10d42818c5081ab003c00980110d3223fc28a88ab01aa3dcc4ad8033005a168c43f8539187e10d447985630cea123243fc00f0026004434c88ff0a2a22ac09480d5068623bc45a8f8712c622945e08cc50d4a161c78b88fd0e961d7a34cc013001e004409480d50692239c1a188ef1ee6256c7c38963116a19042f08f6501ae3e443f4887f114a22e44688753036e23cc08f874d0a6e16842d6862312ee1b747ad8784898303d419340d59f0e258c0098011001e22d432085e11ee6256c47d88c512162bac4818b31165e243c3d6890d17722e3c4828bc102523d9401780311ade168c2d788ab0a2a255c34c88e706a606dc26083150a6e0df408f8123122603540678ba49adf3e1c4b180130022003c45a86410bc23dcc4ad88fb118a242c575890316622cbc48787ad171e04a47b28539187e14f422388f31ade23fc28a88ab1eae250c2b28f169eaf3e1c4b180130022003c45a86410bc224f449a802f004604440db80f901ee0d4c2c485851c96189475a8f570bf935be009800f00223e1c4b188fb118a240c5988f7312b630fc4798539086a243445e890b171e24145e08033005a149c34c88e70ade06dc6b784888e9b04a4019802d0a72177c21a850309121d3424546999f0e258c0098011001e22d432085e102523d941a4834111f623bc4628c9703ce24147698b11178a1a6275ac2db03ca08f25d2cf8712c624f449a802305b60b641198eb5174913067b9895b1f0e258c0098011001e22d432085e1118a242c575890316622cbc4828bc1121a3d9449e8935004614fc5e6862301f203dc1068e4b157610343e988630bfe130434184a08ea7190422084131dd51a667c884c7081a1d4c18686989f233e1c4b181e717822f146628ed3060a0c0414983911ecd3dce28d8f729eff0dfc7dd4f738026004400788ab0a263dca480c37f05c624027b9c58312ad3d9e7c38963127a008c2638f63881a0c346274eb7821a0c9a714c0f71e9916fe2df8c1096bf079c5af87371621314e35e88fc8bab1b7c3b7455b9f0e258c0f380130022003c73986031da61a942f1896711ea1bcc4bf8633086a0824236823d0a97140c16b872e8a8f10242f28602861b24d401182e705ca2b12094c129129e004400780130baa23bc1bf82e30a8e23ec7c389630ab6255c7b2854b11e60c346298fe306420c7c4828bc5126e0bfc4a380d7043638a44a14c53929e004400780130baa23bc1bf8c530a8e23ec7c389631eca00b401883b70e8239d448789470f5a095c16b83e0861b314c0098011001e151c47d8f65006600b4286848b086a1144229895b11821d046208f668253314c019802f005a004c008800f00623adc18688ef025200842a588f31ec63db4286845109153d8e0098011001e151c47d855b12ae3d947f18321121a2ee47b14f6d87960f2404e454b98a6004c008800f0a8e23ec2ad89571eca3e1c4b1802d006219242098745120a243c5e08b5d178a1eb42a5894704a6087c12b88c105ae17845888bf701ae0bec4a18f731fb504a675b8011001e004c018802f061a23bc629854711f63e1c4b1855b12ae3d940168741120a240c5e08b5d178a2cc409489530c92152c4a38253043e23042208f668253156c0098011001e151c47d8f650e82240c5988c53025210d429f8f6701ea259c1908323044e114c1e5809c825314d4019802f005a122c246850d0ade) (ReplayFast.packedGroup 6 0x263e03380651a0925de18980c3126925be1f6853892d70234045808f0a2a14e42d189d6801f003c7a54967801e3c7236cc00f0db11b1600786c492c7003c744495b801e36924abc00f1b39254e0078ad68127003c049494f801e36524a5c00f135d251e0078d9a8123003c0484041801e010204ac00f0129010e0078042808b003c0224943801e263a368c00f0da124f60078d74926b003c5b6489d801e2efa405c00f161501de00780768d93003c36447d3801e2b623a6c09f1276035c0db8c51024a39c43d9804c8d971b2c4f5442d89aa10b23a5c5b70ed91a662b281308d17133425945f386763dba2adc17302ad12862f48822834f0a6413d4129882a103456040d5965e111c25087d2813b1784036806b00de0272035cb0f121201aa04ece4b157608f41468ac880df08342f9862480db0794035c1df158500c629581e70046103418083050e6e0b9c0b686010f320a4c3de402d801e010c02082e31a4a22ba011c1e105ca0c02009cc270a55004606b8238801f3e1c4b1893d126a004c0088023001e3d94094802d12860d241a0834511f623bc45a81e70c961d1448289031782210c5aa8b31006225dc035896b0bc6325c355806d11fe145428988ab1b66256c6aa8b270ee21a0c0c6857902c63ba2036cbc11f0e258c3018d6f01b23d9c430406b801e004c0088f8712c604a40168943068223bc1a288b503ce0d2447d8f650c961d144828bc518aa22bc5c280d512ce01ac18c8f6d0e0e18e427a806c80d7003c00980111f0e258c094802d12860d044778345116a079c1a488fb1eca192c3a28905178a31544578bc101aa259c2ad806b00de1a946c1857d013a069c7c7457d8e123dda0d3c02d1286004c00780111eca04a41a488fb1f0e258c1a288b50c961d144828bc5068223bc018897703ce3154457890d117a240c5aa890b171e24f449a802302fa04140a9832706ee069c104837d03523ad411e830505b203646df406f9f0e258c32581e7127a24d401186010c0e1cdc2f385e50a2a305c17e830112ae0e4420a868a80d7003c00980111f0e258c094802d12860d044778345116a079c1a488fb1eca192c3a28905178a315445780d512ce2e14035806f0afa0ddc0ac809909661bcc036457d801e004c00888ab006225dc1be85a71f0e258c0098011001e04a40168943069223ec1a088ef006225dc1a288b51eca079c3258745120a2f1417e8737192e1a9418280b7115631544818b55108624f449a806f0ee21db41e083bf0dba1a6c24984b30af213640b58de88ab7003c00980111f0e258c094802d12860d044778345116a079c1a488fb1eca192c3a28905178a3154457803112ee240c5aa806b00de16842ad8dab06ee1db41be86dd05fa1cdc64b86a50d3613dc259455b8b42004c008800f025200b44a1834911f63e1c4b1834111de0d1445a81e71eca192c3a28905178a315445789031662242c5c78b85178203544b3855b06fa0c1417e85150e6e255c64b86031ee203647b3832704123ad22adc0130022003c1ba837704ee067c2be809d0e0e01b634d86a5157e314a018c00f002600447c38963025200b44a1834111de0d1445a81e7069223ec7b2864b0e8a24145e28c55115e2e1406a896700da01ac1e686fb17121e143c488fd076a0e4c79a8be51b56067c0188f610eb500c61e68f8a805f1c143c0402d836e04a4016894b0ab63ed44a78f7f1eca004c008800f068623ec7c38963067e22d43258745121e1eb41f183bd12ee156c016894b005e00c418a8f65002600440078129068623ec7c38963067e22d43258745121e1eb406a89670df63f14572455b802600440078fde84a31acc019c3950eb500b606a896704a200cc42c838f005a004c008800f1fae1a62019cbaf17de1f1c4098f8712c609440f4800f0026004401988ff01aa259c7b2838f18a21454455874112de3f5c28988b512b60b6c0db85a3164e244c089885d048622f43a68c1e84a3003c0098011006623fc08880d512ce3d9444e88fd04a2231c3f5881311022ebc7ba800f0026004447f81b71f0e258c0098011001e3f5c45a81e70a26256c49e8935004619747ae85631f92254c60f80f9008e2f442ad8edd047e090c0698411055e17f2128c00f0026004401988ff0222227447e82510e961a94635802d84a2004c008800f10160df41bf802d115d094642c8251128e265c19383b71b11265e00780110026044401988ff113a23f417780d512ce04a4036821f044e0d4c17086bd0de619743c6872c928f003c0098011006623fc06a89670222227447e85130a2a01bc087809909661af4379869a84a3003c0098011006623fc06a89670222227447e851312b624a428a88ab05de04a41be837f115e09441a9821f128e0c9c1bb897f8336043a4a3c3b7079a30544bb4251801e004c00888ff04a204a23a5c00f0026004401988ff0222227447e8129128e0df41bf88af005a094678b874b0ec500b6088885905de04a41a981b701aa259c10f8f6500da00b400880310cc2094416b82df07ce09f462249479f0e258c4b585e3117621640078013002200cc47f8111113a23f428a88ab1f0e258c06a89671eca24f449a802310163f5c2898f5d116a256c2b181e7036e36244898953183e0ac42c280471d7e18042c488cb189e2ee476b87c49017216408882ef01aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2afa235c74d0c762abc4e98cb1195e26fc32689cb011e02340458fdb1c5e3d2c1a489bb01ae164c4f58cc11eba1bcc2354fdb86863d2e3a8895f0f1a32f662689ce99631d34557863b0bea019c4ef86410c7e26fc4e5834718ae347c7ed89cf040a3d2c2a24aaf8c7617d40338cb1155e279c65e89df0c8226fc1a38c571fb6081265ecaaf13ce32bc65e89bf0c9a272a557c63b0c9618f432489bf13be2abc4e54cb18c7602b40548cb113ce192c31e89bf13be0cfc6194cb18c760d0c3aa855d1962272a79bc0b305fd1d363a689e70e7a240c5aa8f369fdf17843124f37811a022c0478f370b5a34223a6c74d077a271c1db897b013e0234045893b011e1ebc4e78fef1252231c44d87c717de3fac6ed80f517220c84717832906920d1c4dd89bf01ae16440184fef811a022c0478fed8f4a3cde4e9851b1e6d3fae7f489d28f5f144c3d74f3793ae36ae2d3876c8f5f022c28a85190a2e1ebc445837b03ae0c7c1938349021d327628a89d68e9b32744ef85e11e6e279c7f489d30b5a1dcc49488c70fd6204c3e38bef196630fc31186250892111c10489cb13a6277c3a68d1f139d1d364e585ad0bea25ec04f808d011624ec04785271bb603d42ca8dab163215a471789bb065a3f1407b8591013a1d327f4c08d0116023c28d851313ae160c4e74c9d993a26fc65789e71e6f2dd43b74c9d8bea019c115876f1252249c5d78b850612279c64e89eb1a022afc3ad859313860df41c289cf06863bc41878311138e333c2ac820303a63cda680c65d1a013f9635385e3190e18047f1c37d03b60c3a7f0c1d3040532763b78929175e0c2464e89e69fbf24a45f7853c993b02bc0568cc10cba1e347ae86f30e6a093c4f186a50bc632743b74d078f1a341a7eec5230a42222a7edc0ad0152095c0e982549fb302bc05687330e5e1af43c74fd78b6e30fa7e9c08f00d2145428c851709662c1c4454fcb8ee2063429e4fc986721d0a65fc0af015a1bec65f47538ea611045f4887c9f8f075c1bd4fc581f2170429e498789d6261a5cecb3116aa2e727ddc1f706293ed61df86eb0edd3e4628d89d69f1f0e143ad4aad8cb62ab25abcb570edd3e2e3b8876d189e0efc1e08f9a9f0f0c4c05f89349eff160c4eb4f758d4a2b32071c0e3025d3dce14683e084970c9c12583209ee31cf457786029edb144c2304f67835a0f8a7b2c6a70c013d8e20989ca9ec305ac1824f5b912614227abc58713ad3d3e575892b0f493d2e3c68c4c9dc732dc3b74cd3815e02b435286a719a5327e77189df096a274c6778c9f13b53b8e37d8cc09daf377460a4699815a02a410f834504a9044e34c89df0f5619540894b338a32222a3d3c0ab01520d0409b411585ca3b8a089c69913be1eac31d89db0e7a240c5aa85ad166624144e58ed716621dc43b682bf0dba06345e2897b013e0234045893b011e3e9429c87c9086a10e408986391c5e087c79689bf0f320ccc0f380b305ce0c02089c69913be1eac31d89db0e7a240c5aa85ad166624144e58ed716ba242c5c788831662044c4e78771076e24345dc80f5064e0c84104821f06520d044df89bb0f4e011c12080cb07ba0492089c0f5015602a42098fa50a56032c0b581311376045407c811308ea130c4bd809f12761dc43b683b7057e0c9c55d8209043e2b2475a89be85db1e741764f178c62145c22e47ab8d32277c76b80f50f5637b63a0890316aa2cc42d68dec8f5702ac05487aa9daf3b5c2d68f170a793c765cb89be9e2f2ccc4e5869913be2fbc4188929121a1cf432789bf0eda1b745cb4ed78c7616b4744c73d1937240c598853c96671a644ef865f0d322ccc2d689df015e02a4034848f092210d41fc8431193638a66f0874099e71a943974c9b815a02ac054808d0116023c1948c9b137604dc09c80bf01d6222c1128e2f04aa0ccc4df4b338d32277c05780ab01521964599848f0922273c21a84051c5222944188b5d121a14ac3a080cb0652326c6794e298b5a14e23d5c329026e326c4dd4699815e02a42d687ab12062cc434c8cdf139614e421a866b091d337e5988c3e8f5714d439e8619015e02a4047863b0c8636944e546998b5a276c462890316621eac4dd8dab015602a44b58c3f0a7a337c4e580f50a621a626f4c18d0f911eae4ed88c512062cc43d58daa9b7f14242ef4dab80d214e466f83fd08611eae462890316622d5431e897b013e0234045893b011e146428a851712d614f444589d701f203dc0df8c151aaa0afc7a647a78f4e26ec3d5897b013e0234045893b011e146428a851713ae222c2db8c151ed206fc29c83c1077e38a23d5c535011a022c04789df0a32145428b87ab13ae222c60a83b71a811e9e05580a90f4d36962478f49092136761ff869a9b3719340f38c35126d36561d183749b070c8c7e583209aeb09e43504c5386260c3c0bc8c529adf0c3c682c39f074201da644c313061e1844309817909aa314e1548076988b15e40c481631bd1309e3b1875f074e227260fc6c907561d8a5fbc8c70f8e3ce430147b98d621ee25dfc5db1f4d2db63b78ba91f9e0acc55d4b61805600a43034b5f928226e43e04b0b8c6618c4227822500892b6603188eb0d692b5e2fc8f38958703940768158818f031c4d34ac19376005c00c801511cd26be18f83230342043a4cbc4911e9e1232078c0c301e1) (q (ReplayFast.packedGroup 6 0x2b405786fb0e621a9433089bf0f36278c2f18fc9120a2f04624894f139d047e30c811313de1e6c4f185e300ca26ec05780a90e7a24145e0821313961d7c35285ff0c02101412784890922047c33c89bf198a270c08387a68427044c4f7879b0e7a240c59889051782278c2f1875f0d4a31244e78c5b04250196032809f92d627aa033c11319a627ba032c93b15c2242c04f89df00ca279c31e8c7c80cb044c4f7897b00ce01943b1880916660eb4047808d011638bc1be811313de25ec49d88cd107e34d44c789bf03ce1eba599c11313de12d44e9879b12f6027c4ef8545137e19043a38bca8f5f0c1406b87af139d25ee49d8ae11216027c4ef811313de23143c589e692d70234045808f0b26161c64e89ce927724ec4b589eb011a022c047897a964706dc1c98b1f87c60fa415882dc92f714547ab496b9276027c4ef85e1022627bc046808b011e1e244b589cb0c7e144c28a89d313ae174c2d1877f0dba34424b5c11313de1e243af86a50f36277c4b5824f0ac6279c31e8b0e92d725ac08989ef0f121d7c35289df0bc202bc0548d2109222c7c4f3840519ee17fa4b5c11313de1e6c28b87890ebe1a944ef85e1015e02a4047863b161e17fc12784051eda122249dc9cf022627bc65e809f13be178449d89e7067618f43a1890d1772242c575879b13c631ec05780a912d6272c4bd8b0f0bfe093c202840d0922122433c8435137e18a448481df045e31c4603497b82263dd44f7496b939e044c4f78cbd013e277c2f0893b13ce3dd4624493b822627bc3cd8c6b193e1a94690863b0cea3d8c2ff484f822627bc2fa80af015a1ccc37a8c2090131e1c1948751066e32e208fc08f0802118204fc09f1396197c08f46cb8a3e1474445411f823e1b2c04f89cb022627bc08885f50df602bc05480690c622f6c227856f08621242365c09f1396306411285171665047e089846913dd027e08989ef0df6027c45089be813f1b2c404811313de11a44f3833b0e8a24345dc890b171e06dc3c489eb023e011c75a8123024a08fc05981e70b26027c49d85970b321e843ed80de9013044c4f7846913ce1bec36580af015a1ccc33089bf067a202431c8b4d109d253e08989ef0116023c28985150ba61dfa427c0ad015e044c4f786fb0e621a9423489e70d9608944278c49139e144c28a85190a2e253c3bf484f815a02bc08989ef0df61cc4352846913ce178c3a189e3120a1e6c0178b8513d60f34665875a9013011c19e86cb086a20245918470901310d43658413139e1d0c4818b3104251b2e08989ef0c92279c234c78b197d084e289896b13a507062f381c10c01047e08989ef0df6047c4f382090cba18ca08fcc4d1396047c023811313de0cec3248209036e1d14486890f17721eb409180f5064e0edc1e683e3138e0df41c286ca823f023c046808b137e315c717811313de0cec62689cb0c92082430c897b127606dc3a28905121a243c5e08bc5177222f43d68caf064e03d408f812318be033466082bb042620244038b3f1d562094427846903220f1c1bf8c5507d2189c16e44698c92027c49d85df1d9e11a43de81e90c05330608989ef195e06dc088808b00ca3bb41f189c706fa0ddc68981590a36043a657c3b7079a3bb44e34c57841202b4054833f0cc20952626c11313de08241ec4c19822627bc1ecc6fb07b11d4e3e286998dd61dbc15d8fee88d716b45988b5512f6027c49d82e705ca2f8c3b68b9d0a7a1e6415f8de882273fac23581130dba1a644dd8d1f139630644df8d07139e1d4c4ef8cc118991d4e2d687529833347c4e5811308d61b7405780ad015232bc1a389df0bc218fc220867718ae1cbc12a81db0d4a082460c86009a0f044c68f89cb0d3226ec2d6853508d61b744df83371e2e277c36f8d070882278c4f58be910aa3b347e989c69e2f023c32e8f169a3f14d4089846b0dba3d2c68f86630a322c2a7a5c46b02261b74046808b011e273c2c9858313d6275c68389df0cc6148c5854f1d8b063bc67ee89d68d3311ac08986dd06921a6477889de842b202410a4ef1998227ac2c989cf199f159c778469982260d242d6846b1a0e27ac64186190a6a02ac054808d0116023c2b38ccf1a3e1d5409c81371c5e272c33b80cb01ea0e4c22089bf0a820cac0f388a5178a0c12089cfe913a616b44f3869913be18f439e890d117a11ac37486eb0ed21b7436f89e31fb2242c5c789031662044c78e8f4b0bbe2d547c88fb787822f8a7c8c97b013e1e8c44a8f5d9f6e14e27a5c63d12f6027c49d81b503621f1462785390c4211044e58679137e0ce475a4f1d8c7a1cf448688bd12062cc476781b7137614e422089cb0aca16444e74dc5851a0a4c1f44d0185160b72658c5831f212abe1a0830e8d333fac4f381130a6a11ac36e86990ed22abc32f89cb0ad616b423586dd0d321cf44818b551b6e2f8c4e38fd30782044c2d6873d121a22f44818b31120a2f04235897b013e24ec4f1824f0bc61b947b886010d56383c29c81b51b892abe4f380af015a1cbc7ec86a513c6093c3a6c5e319311a6631d864b1e3911ae3a6863b155e274c23589e70c9618f408989bf13be1a6410f89bb0ade18d419d84350e82240c598896a88d71d3455789d30b5a18ec046808b011e32c465789bf0c9a272c7ed8e2f08d6273c2b1876d1eba249c4f58b851a02) (ReplayFast.packedGroup 6 0x19436c46c580ca1b124adc06512b5255e032895692a701944a9494780ca251a00bc065002d005603280148033019400c46d180ca1b4269dc0651a7524f6032893c9a5b0194696489d80ca2272405c06510150146032805080a701940294b0180ca2c0203bc06500ed1b2603286c88fa701943e94f3b9f121d02799c63d03d22c3c14982fc9e4b197c37e8f1d88a618da78bc0650116005400c8017008a18da78ac5e10c7a17fa787c5170a320c4c0f880409de305dc7ac4edb8bc63d92766c37b02e60562754c3451c093a9e1968f20967b019400c8b3c96fb01942e485cb16f939563ca8ac905ca26ea725c78113de0c9a26ac06503fa3d0430984d518a5380e5a18c149a0b01946824de980ca00647014b1d80ca0c8c31a8b1d0c6535de0d28d769baf10fc28284729b331a8434d82cd04f534be0328017002a00644574d1f8fae1f8268cc2cb04f5307e0328c1f0ebd344e27a83ff096512b600f84ad04f92cae3338b2a9a0f042c1934cf983e6368267bc01d021d33be388878498d3066c6344cd38bc23122665c6550c6533062f18c870d4e1b9c30087b902da0a3c56485b3157532fe32c8632997b05341bc4cb98dbe28c2589c679162532c61ea83d31c5d0936032824d00a132be2768ec6995b0a5c1704c9f84b21a3a64ecced18363e3a64bc2270c651dd643089270ee9323e1528374990b3e3c60d8db6959f178c5674c838962117263bc6a71a5d31c652081e7141931a6062815698bf019400a896698b7164c5324c578b5e273a626c21b063d307606b832d154d305e1a3837b03ae08a25edc3d317b5301e2e6870b0efd2f6e386878097871c045acc065002e006400a88fc891b123424784d108612c760d08b009627013c12a49ef85a2022e032808a93b70cc44ed49eb866a3c3a002c2ef0009279e33f8b588d8f1aac36349df80ca05c403b49db8c9a3aa2036c02900d904a6014812893a700f47a640058ed200124e7c03b1c95272e3218d10938f0ccc64b49bf92ca3952480c32b120126ee1958c16931f1b3c78a49098c8224224bfc3f31bad25ae2f48c6892c7190476d4919807a3c92445c7050c710fbe1f78f328f570a1c48c446b85923a9a0d3c1d5034d095e0328017002a006446040fd81fa02b2057c0c512fd02b603280150032005c4a140a9943a087c54a408f80ca2c4a045c01712c501a65528ddb14f1019603489cb00ca276c335808a811b080430a408b811e023404580a91c5e02b4197832d13ce095c4dd40ad92d627ac03289db1a321d044818b5512d627ac05780ad011a022c047898f0e6a1cbc3c486dd1fda27ba12bc069139601944ed80e386922072055cbc51a4d02a603289db015207dc3d589d2815302a403489cb00ca276c445841d139d02a64e389e708d6095c4df833d13760ca405580a90206038a4e9c065189a276a12bc46b065201a44e5806513b602b405481fd0ce6095a235c46b00ca276c03489cb084e273e4c7806513b601a46cc89ca88d732f403289db00d2272c335846a8f5701944ed80690cd6272a235c9cf011a022c047846b1962274a235c9c713ce14d403489cb015e02a4047846b068215bc3d58491091e27bc58e8f4888d7273c4f38741120a2d744818b3100d2272c03289db015e02ac054846b13be07dc60385390a7a10d407a848b190a04ba4efc06513b6184c642831288d7273c032846b13b5271e03289db00d2272c67c8343139e2074235c46b0d97006c0fb893488d70234045808f1e39027e3f588130246307411f4069813e263c647806513b633bc4f3898f1786118c03486cb0e7a240c5aa846b0eca0e8c4e383bd17c6315a235c06513b633bc4f386cb1786118c046808b011e01a4717832f08d619544ef8bdb18af274c1fe8513085511ae03289db19de279c365898f015e02b4046808b011e184439781db0dba35544eb846b0a36274a235c06513b633bc4f3832f0d961cf44818b31120a2f144c785ad1c5611ac65182fc8d9701944ed8cef13ce263c05780ad011a022c047863b0c9e184439789bf03e61b747a08e2f065e1d044818b550eda16b436589d2989b263c3084c2185fa0c1417380dc9833011c19b824297872f0c03289db131e183a5e1c06513b62f0c33489e6980f0234045808f0b463bc25e1c06513b619545e14bfd879a0c7a5e1c98f00ca276c3368fe913a6277c31d8bc317b627bc4b58cac97b716b43a28cdf12052f0e19c89be966715044f1cb2d17c5270e08383410645263e03289db0d9a027a4bdc9351f0e006c6c144698ce211a24a7c5b1182111b623685d9187d24ee075891786960c4a3cdc33f061d1d1e1c5875a88d3159c089c3510ea9019e334875480cb044c4f780670f1611a44f58c8300ce019470a89ba88d3019c08989ef096a274c23489df0f3601944dd8917137e19043a38bfc922f019c03289bb109f0d445e14067822627bc0338789013d21260ea8202901321241ce411f84f21a72033c9e7022627bc033863b18ee213a033c9e7023e27ac404893b137e0ce43a2806513760d0403389169277019c03289bb06961cf448bc905170a01944dd875b06fa164c7ac89ce901327ac033808d0116023c71783930f5f245c39e47a787263cfc48d875a823f047c4f343ad842e0c7a127cc41164d084e5e08bc51e75047e08f89df022627bc58e865f1396))) (q (ReplayFast.packedGroup 6 0xc541a080eea0eb0d341875073954a16b453c50718b5a29c2837c5ad14e541b63f7862b14ae110453a506b91aa2a2c2f48a88a0d316b453b506796ea1dc2832c5e31ee1418e3d688cca0c3417c2518fe8a0bf16041b787648c5f182c00f842b099a13442c0850106e6117c31781d8a0bb1454218842f09a211e4280505b874e01da82cc4d10855415e03b84ab128d32f634e86bf127a341465e50558342066c1bd505383ce0cac11f50518c7a233c7f7504f841a41363718624a04b005c812504b8e621cac16082970cda0b82824c66d09a9411e1758820a08b1c143c2485190a20f1a821c65b0c65382e09e8e0aa0131154804503f8b9e40fa820c789186940fe2e6808aa07b040c1a95005833e0dec6bb829b04f9154e1138327200a154c6cf4ae58e062b9281dc82b163d40e610d8326a06f0784562503587a60f5400c4f1d8e1e3c72819c3d5206304141924fb18df63ec2802ceb7064e341c802902700813ade1ea8eb6a05f0e4c1f1502d88b634ec1e483cb015940ae4f78634a053243445e85dea04f116431c5025802a006447c502385120b6c12142a38e661cac15182e0a043200c3de501f821a0f546a0851d0a3e024280ec4b11b31327e64f8374a0370cfc6a150198032005400b8020a02f0cfc611501581660402809c7030e02259a808c33f1899403e19e80470e8a2eec090500d867a011c5bb500b8c66089c07e50098cce18da69ec2e11a79401e0fb8312a00b1c3c3888c5ea00701542b58134a0030f343c24f9b8df20b7c39744c38dce3e6a207c4c3081d272e36f85e913953e567ca873c9fff34e43c0870118bd3ea61d18c050622039c44e4e118726216448d89291f520f8c55f828d16da059c7084ffd8d463fee14e846a9fef0d241a380509ae70e946b94fd98cf6158c7e9c3470ea9019619f80649f930cec5014f73935e085c0214f638ac619d46904e7586fa0dfc5f28a429cc707cc3094dd18dbe340c3f74c358ec61d7c5d9c6d3001d2e3649b85e117191d4e3198e210c690eae28983ab1f9229e22fbc1a3034a35022ddc275002d0eae28983ab14e214542dd8a3d0a32145c0108f630da622742fb8a29001e3fcc3b181f10f1236cc5098e6314f517de28983ab14e23d8c35e8a750bc61b5435285bb147a146428b802105c630d45d9864b0bee284c5c68752986b28f41bf832f14ea178c6e885f703b630d462a45f7947a0dfc17181d904b209fc6d082cb15ca29ec1de85f7108a0d926e8c2e31cea1cfc5098905043237427b1c513075629c428a8a6f0b7628f428c851700422b3453d83bd16f624a43e38baf0612284c3a985f714521d04194833b062603ac4fd45f7975e1f1c171832f18aa17dc411475383b607c462a8a288757144c2dd8a3d0a32145c010875303e607dc36683aa8ea7144c2dd8a3d07521d4c5144cc18e221e023a9c6cd159a184453d866d00090eae566824687531d4c1d483ab19811d4e7f986d90ec916ee289851514de27444cc89591ec624144818b8516aa16ec5388fd314f61d4c1be8f73076e0db43b78ba90ee23f6436e85bd14f21d6c35284c90b1e1a7453a86af0dce17f27b9cf63120a240c5aa85130b7629c47e98a7b0ea60df44858aeb170a146428b802113a225647b9815d074e05cc53c837b0eb609e40ea86a5099229d43088e810d5e18ec3368a731592284c36f87ef12d617543b6820d12313dce7b1890316aa144c2dd8a711fa6145453785190a2e00847fb8fd91ee53fde0ea826d12b51d4e2898a7b0ea63fda7fcc3c9002d3fde289851514de146428b802106ea07547b986cd1fd93fd62d084fb0eda18e436f8a729fe703b418a4ff18cb203f27f6c6151fd710a47f4c7651fbb0e9c1d280769fb71d8c3af83a70db1368e24a85fc998301dc36c8da28b77144c7e98a7b0a2a29bc6608f6312062d544858aeb120a2e147ec8a790b760df41ba8753876e390c3b845bb93a226644ac8c870eb629d435286b30d62163c34e8c4f0dba1bcc3b7876d14e606442dd863d0ea53f662898a7b0a2a29bc28c8517004236cc5bd876d076e1b741ba837b12a60e9c53a81590dbe066c6a08a729fa7144c7e98f6d14f13f4e2898fc98a2a3e462c38a6e9983144c28a8a6f19823dce2c38a789983144c6608a7b1edb1e2461349a7879a2ff43c28327068a269a660c5130a32145c010827914ea178c28a8a6f03ae3d8c4818b55120a210c5c28bc106aa27444cc876910423db436e86e50dbe1b9c53986330cc2284c6608a79184e1c846d98c0516f628a44e382e70d063112660c6dd0a26146428b802103ae09e453a86df14e618e4319865f08ba02645278661142618ec372851503aa27444cc89591db6321c66081e706fa1dc451483b706ee2b0c18a4f6d8ed2390c3b648dd8bc6321c35388dc9767144c7b68a730c76146428b802103a60864509864b0c9e29c45d98a4e9ec73d8c3a04f6d8c76144c28c85170042190c322863d149e284c53881f317653d96387878509f618e27b1c5131ec60cbc5144f638652144c28c851700423d8c19189af01d63c3c7a64f63842e3d3619c8a129e9711046534c378ede2ea461b4f4985263dca144c28f05113cfe79f8a170c8a2a2279fc63d0c962862629ca8f0c96287a032c06518a535be0328d6e984f01946134c8980ca3222007c065001d259e03289668db3) (q (ReplayFast.packedGroup 6 0x197c33c836f215641ac7628221064e24740638a8f1542287c1a09082a1cb079c51a436f8b92172c1b75095918e2ebc4f39094a10728d40f39082923b438c48e908ea1c7164c533491d8d4e279c570890b123a1cf452350e183ce419286fc5ad14e93a867508a70a1b717548374d818b921c2c6c050d78342317a5bcc7a514792ad604990c88efb299c3be8a6c93270b8c4f5477d8baa29923a6c341062518be04d83d686e7091c5228a411492291c86186a70e990dbe5ac8b7d0032005c00a88f5117e1a9c5bc89b682df14543be862f076e18ec55a836f0a4605bc337841d21b505be1b781a502de1df48538ab50c5e0edc31d90d50d3613fc00c866921bd0dbe0b7877d06de264c1b950a19a0a0c523bec5150ef92ad61e6836e8efb0dbc0b7862f076e0ec4850852306e62ad434d877d09fe00642d0863b085e19d486b4ab585a62ad404943738b020dcc35050df802a436a1b7c51506dd43760c385fca193005400c90b886df05bc1b7862f0a4219ac3a4505f8a4602423a4d0d50e9210aa4c9c66b21a90dbe317816f0a2a0ec4850836f21820ec400c84310e9301d46cc436f85a61a6a0b7c62f132605bc1b7875f0eca0e941d38077099a109420f852320be010c02085a10ef60c8c3a490c886df14541b750db91f2168483388fa86df264c334836ea1b332dc2ea436f8c5e264c1b7816ea1af23ec83388f886df18ec30583cd06de19ac2d085212193146c29188fb0caa230647c802111ea23cc4e588c086df43241db84050a4643142c08521215643041b788fd11f2010c47d88ff10a621e401a80410e7a0c8c0098baf0652032c70883151c5d435626683fb085505be864862f02de42ac1eb50d3948e28cc1718366a1a337d45034ebb95462a6c52c8a77152a17542208cb712d5250675d894082df14540b7877b0ebe18bc867c521219b148c865d0b911f9432604c8d3321413b961718ee4a18f17a46ee85d49cb7091c5254b37966e25320b7c9930c1618bc1ea85210a46010c01f8041218a0c8c2c0909b02ae01cc0b9816f0856396c18a84830ce604c41a949938a2a264a862cd3307f60252861cc71144532e665c8a2e9ddf3bbc6db50bf87f21172858c0c5021d247648e8f8ea14b2a7436f8a969327264c1d890a520be1d7c3bd862f0a4242c2859ca91153e178c83c50b18a36148c4a550a58c5e429433a8521085d4296202863b0a46148421788fd11f623d445f865f0e7a2b3e57789e689034294240877112522ebc39f8ace93270ec4850862f216642fc1eb83b1214243044c990b10b0142fe1d890a107ae0ec48608993217d43062908523012942fe8468019217b005485dcb592173164c47f4993803200544c98430a16f29a485ac593154142ce31790aaa1631dec3af509b8182426a855c5210a46024a6c6c593154912066c68aa4886712042688432876701cc03a83b288f311e41fc842ea13f0e4c6bf4eef9c6e3bba848c09f125118be28a862f003e427c855860b2162005c0a981a50b0234cc2559090a1630b3c857c27303b142b61e783d1002d42ae84f862f076242ac0d28ff8a15716040a98ff8a1530c2450950a38612288284fc62f213e19ac85150a785a60b2c34e50a38c5e427c240801f08620ec485080730036055c2c090a30a36175a600cc01154542964618ae116aa242c3b8873f1545428e00d81570b02005c16282d30ef61cc284fc01f085e10ac30584cd213e42860d2819d0b01427e00b808f0596076284ec3d507a6005a84dc17102ad18be28a862e913329ec54c889914b942165528a9d1ba22a5a442c2e3110918be00f90850c5e128c848401380261cf284cc5e90c493bb65218a2f1dda280284bca670bd22992849ca671ba22992317c0990c5e026c84983d6a12b1cf454d5093a10a18bc04c801f003642340ab8073212319ac215508f8b26298a842c62f003e4212846c5c90b0142161d8809b013242141eb462f8a2a18ba845d06b20b941ee5458a711512294c830c44112d5417630189e71462079c50d4acf95362a345678aa098032a6c5468a951542175460089e69edf2a8c552873d15de3632760cec115352e7e54586df151118be00f862f0cea19a4217462f803e006c1db863b20ba19ac305866d0caa10ac0398075099a13446ba907b0c5e16842e184ff20c230143b280f306fa0db40ec8209063a0c648018f6f173e421c8368dd1153541b66de87449edf2a8c5048dbd1edd418604d8ccc8c5f417483d801f0cd610ac2668d750caa182c1db863b20c2146c2c0862f06e61b7483681d8a10f1cf454a508195462a9451b8dbd07263e9a836c20920fa421c575906d211141f673f8aa4a0f719ac2e487010a3618ba82ec09b003e101431d8431076210bc03a84d11aea197c33c908520ba13fc83d8207180a333283dc4ff013641ec2d0906b076e0db40ec8209199a301483c8b9f0e7a2a6c6e88a94a0f341f451b505d803e0ec4842863b080a10c4039842f0cbe19e46ba906b076e41842c0905d06e60dbc36e907903b642043b78929118e2ebc301873d151941e6835801b076e41dc0ec820920f2421c57586252113316c54b508792561dba83cd079154942162e4870120b9420e7b88a8ea1032a8c83fcf71152141f65518a211522079c7b8507b8eca33361708ccca0f32a8c5108a911b1e271c51b5077861e) (ReplayFast.packedGroup 6 0xfe291851502ae0b0c0b784050c7600fc218842f08660ec423c807502620bcc3af876506fa2b3484d86790e36081c268850102a60dec0eb81508a03146c280906b20f228745468a33152a2a6c88481e706561b7c5fb8d488a03146c39e8903227a14042bd837b03ae13047fa44d191f623bc45f88b521c223d2179c515007e0ec4291815705e635d486542f3807e04c428a82c3085e19e4202863b20d645148a484832116230c410911721fe0bcc6d04483a1ca287a098c515007e197c217403f807e120c28a851b0ad500fe32a803f0a461454865851b0a2a00fc33590d502ae18ec6ba813120fa422488c91090e7a240c5aa91170dbe1e948954131807e145489c403f8a2a0b0c291866b085601cc07984050c76134447d803f11fe23bc02080910026035c0dd813111cd134628d851502ae1d7c16185230cd610ac03980f309a24354305816f0c7635d4566866d0e36015484a85a10af633a41bd827303ae431409880f5220e259c7fa890320da421c52c8a77154638cc54d4ff58b422d54598853d14ea3fd453d50c586a60c7a84ac51b08be16042808153227941de13c837a85871454161491783e2245a7b7caa1154a2a5c53c8a9d14b61cf42f4911c858744fc2178675227e10bc32f913f02ae10cc217816f218a18ec33c90fd0a360b0a6d0c9e71572321a389caa1143e2a5c36f913a858730142918431219601d40399143180a35d4389878f080a451429182c31ede41da161c017215e368416187309edf0df46ba8f6f0136333436e84ff0b020dc40ec8209212a2a8450f8a970672414284ad095228e24a43d28a74a1fb05bc0ab8c050a4643f489b5149a28a3dc485b5147a12a246c6435145a11e2a3a8a1c2031fc207541ba8307063d450654d8309143544fe334860b1d0244fa857d0af002d44fe305815702de431460284050c7619ac21584bb227244fc28d82ef06aa15cc83e9119221241bc39e90cf120a242c48181bf0f76220c5758b55222e3c4c3f7896b0baa1b7c2f482090076139c0c883bf1042076455d825910c61f4434a8009093944fe6ba90cea27b005c139822103b1230646088faa2770ce47235139a1fa055c291816f226f433c7e685c90af62bec87c51358dea415a862c4cd07623414305837506ee42840aa89df04e209b486251339bb629ca0abc51502ad26ce04d89b2a263089c18f512d9512286449b8a2e82af055c896912f8cea10ba896c66902ad44ae8778a78a253164c54b512399922a7255ac3850726288a3a4c10518bd055e0ab8655156a1d240ab866b22462a8c888c63b0a364442891cab50e92055c33584050c76448c892c51b0e7a240c5aa8b311296449451c8a43147a449e2d68c3ea24b0ef486d8db6a2472a6452e91218a3611b639e89031662242c4418a7b088211b288fc18d1575447636f8b510f9d446e1de8a38a2334464843873d1536296453b8e338dbe38ca88cc90316aa1db488b86df2111445e8718a9ca2271dc4889891ca22b022c62f8324a2271b7c8854e83968e3a0a062c0c50081444652383bd1d75443e5518a9f15321cf42f4890b15d62262886ca490b2628ea885c3bd1485441e0d19106a21341a45515107833616023a4c5150e912de66768b788e93055c335816f21aa1d2434d86a103ae1bdc2dd815182a20c9c0d18580a20b0ef4881c5ad147944061978a36956b2b3487e8ab484cf0dac1b382b704cd43fe2c98a26a1fb172c0b78fcca1f72cd44a44ab58a2a055c0b78ab4a1f3005c85d4ab58a36148c55a8fcca1e708841934ab58c1618ec33586550cda10ac03985c90b422ad41d990f2a1ef299452f8c3f149943ce00b907704420c9c07a90f315422a5c53c8d3f14b543ce87990f58b2629a2879d06d12062cc429e90eea1e3035c00950ef8b26297a55ac5c9156a23f2876d02103d543ae0b580129f133e2439e4943815a367c4a14aed95da1cfa05fc0bf008143a634d82cd0d411e5e5358a350f2e281a858cc0104360c7c1938345216112060fc830e82af055c240909b8a2a37541d889aa8903055c202863b0a2a148c218842f076201d432f86790d361a846cc86f503aa120403983b320ed40f62dd869c82a3066c0a8832703ae024262ec327063e40f40204c439b7a391a240c247148e290450690c3148636f439f8aef1da50dbe84d8314863729e454b8c3f14b5055e0b784050c760dbc28a851b0a4610c42178433076201cc25d865f0cf241ac18d876506fa31740ab85810b4212046219093841231a6193831f0682031a240c9ed136a2a445258aa3153228845368a7b214641fc482890310c2165459882eb21d201b20abc15718d205f404881bf064e0c84104832906821204621cc4315362a5453b85ad1ba1310e39e890b12062bac5aa894b0fde2864521906f1245252e53a891d17c512064f6897515222a8c54c8a6d14f628248288bcd002617cc06782bf13a50c6e03a807321d63dbc2d0906b12960dcc2408321063e082418d90930196004c5468a9b15421a9c62150eb8b02055c389c099012e1c4c66650e9888e14e2600c01512ce022c193448198020ca4240873f120a240c5e08b550eda247484186df13ce2a5a70cc5991c31439e5208a452186178c3015083877a2902762c3bd1491300652383bd180124761de8a4486df05bc202863b0a2a146c7e6842f159a)))) (q (q (ReplayFast.packedGroup 6 0x396c366897513da182454f85e90ebe1d94393800f09ae129c28d861514f622640fb8cc911f2145437080b114da11b4674840718ad1df615286c303ee003c2558d988e53063c30486cd00421ca43be88fb8c2a07fc0fb8d991ad612ac007477d8efa063c36680210cd644423bec18f0d9a0084335863b22491ca60c786cd004219b4304863b0e52091c5238a43148a36f436f8e470b5a1df2394c6cd0e521852081c103008122d62f5862287632f145c28747162a1a94574418f876218244a886bb031e22d430a81ff03ee3664258852311f122d65528a4b0cda1aec3048a3705c60e2c30a8aa3144228dc199863b03b62c6a0c7c9510d760ec4304818f0c2a07fc0fb8d99096222d429188fa916b18240c789510d7618540ff83b103ee3664258866d0c76340c5ab852311692d5e19c86bb03ee1cfc1de8b570dba1a7485581a69a07148c457418f876219b40c791129317211449483650ede096468a418f8762254435d866b0cda182431d8d03031e1cf44c590de99cf0e2c1718364831f25344e28a491472290c5068a23147a262c199873f12062d542df8b3112162bac22087cf19ce391c31587370bd6063c4e780b307262bb2681c2470a2644324c5c6dd13161a725b4c33d008e03e43a18903121a2cc45dc8541030a048a4a8d095076219ac336863b12a227b44ba89b515322a8c5258aa5153e288452e851b221e29ec106873d120a242c481890d170a20cc5758b31177233243708b69070a1d6c26486af0d0a0da40b190dd19cd2da65c28a7b041a082452589b512ea27b41db83850eb613243578ce701ea06341928abb06520d045648a0902d6059c5b44ce59576166456449518cd618ec4a8851b1edd25461d8866b0c76340c31d873d0cd619b431d890b15d6254450c8a1b141e1b7c6648e9092a318ec3358ebb12062d544828833170a2544549851b14e633b437286e7070a1d6c26486af0d0a33943b883690b82058c4df4ce58dca25944d289dd1c31254675d890316aa242c575890512a2146c53a85ad19c925465c286df12d61fbc2ea876d007a139c1e2851b22321d6c26486af223a33242238951139223dc17589cea23b27444ac8e18a2330d5c47b46098c1200fa84ac63b076219b43358e5b212a444e1238a46a1bf240c5aa8ceca12b1cf41238ebb92162bac51c8a43148a1b7c664877d8a3628f21d8c0210d7619b433586cf0da2053431d8515076234141bb83b70a363aec7b7873d12062d542c9877c876318ec28d8515076115fe52d850b8b26293216ac021079a00fc30a82d503ee07fc2858d05060e425439384d70afe437a84ac021212a437e889837aa12b054c8608d392229142e889837485ab00fc30a866d0042244416a82010a1624441e6837b029a4252285c03f0a160de4393814d00ee15fc26b4ff98b922bc25cdca5b088229e2285c37906ea05341e790ad00ee0b84380850b0e610b56336891100420a9479a4021807e008416a8615180a1ca63af866d0e36244434e44a387963fe216ac0210cda00fc30a8c0512222e6c88c81f503a61d7c3b287270e361ca41d3807709ae128c16a83cb079240925cdc66b0c762e6c681ca951536296436f851b20d2340c53b4b9b8cda00fc0108615180a244431d911903ea074c3af87650e4e1c6c39483a700ee135c25182d5076e146c836890316aa2e6c83785d521bd0b561bd82d502a6005a88cc66d004200fc30a8c0504020a943b25113a15609f287ec37d193d008601f866d004243f48728f77204a44748728f772226409287ec0211eee4394336803f21fa2cf488c911d8c2a07dc82f5119a1ca3ddc59e91138c2a054c488911304020f2c83b5113854a0de259ec015167943f6010866b007e18ec87e861503ee146c889905f8a42417a889cf7721ca095c00c8015203223cc39e89031662449a87ec0211eee4394336803f0c761cf430a89110d3a1b745ab83b702de244400b8c8e9eef1be47bb4c8f991e0802872c4af0dee1a6a870c4411bc21cf284dc6af0065340e6818cc899cb1cf44818b5516621db436f84338866295a010c5150041230636f8d0e83bb0774172820b03a1008683e863b0cda19ac28d83b1007e148c30a852103ee23042d6802087633dbc73f8ce52112426c54d91090dbe0ec284dd08920da240c5aa912b0f4a1dac36f84d0a10336f48368903175e2d5484d4ce59d7633946de906d1216240c4878baf15d62d5459887ad21361df44f68975136a2a6454f8a21221e29745528a7b146e42042ce85e9165e083455f859b187e06143e28f49189d43165ce89bea1371dbc65c909b0baa27744d289651c222a5a84dc9e1135225a47088a9ca12b0a941da508b952a25ac54d4cc3952a28745468cc31465421e1c98a328c17428414c860aa0f317843e74ff58bd218a201fc521007d38ce71989b7146138ce4db8e73143535262e482f30031156e6888a8886df156c1b74ce996aa2cc45678a5d14f630fc54c4acfa2261db24b3ca2703ce2842477cb3f042111e623c8a5691cf1cf456784d08c1734141ba4501973e3422268ca57114611e65498433987e29d2217c4f109fe1cc21d8cc430eda2a6c52c8a9514ee24a42f48cb30f9d0bce3c58d388587286436f8a1a82df054c1bd4157a0ca26dc353848282a313ec27f8638826342bc1118016807f145401f912f0cd2) (q (ReplayFast.packedGroup 6 0x3a562558d738a1e135a666d05d14462d5e64f8d7320b5277e01091451ede1784555802106ae19f431d8309120a242c481890d17822e145758b55117a2d246748e911bf2277c53582511a0630443b883c119c9277e3c783090672391c4ef86dd00ea1afc255850f199a1cc4160869e93bf17844858aeb19d224145e08b4912062d5433f877116ae258c4ef4c9f86ee0dd40a68e6096af242c5758e910bc233a44828bc11692240c5aa867f18221dc45ab89df93be01bc51a4b579a06311a555c02106ae19f464f8b5716362aac74a4e459e921802555c63b06721cfc5558e44a0bb003c3b24aab921e1eb435e8aab01462ba60528ca307d12aae31d846315d224145e089090bc2242c5758ce91692243c3d68b8f15563d22574c63b15d12d5e8448b571edf28442c98a1e96af18ec39e8c9f00422d5c33e4ae992162bac74885e119d224145e08b490b622ba25abc63b12162bac2f08ce9120a2f045a4890f0f5a240c5aa8b8f08c63dbc4f48b5714d53dbe49089051782258c681863b12162bac74885e119d22d2475dc5b10b663392748c20d0dd63fba4efc3b71d8a34141ba8d5306ee09c410189df0629105653584151cf713242ff4e6184e201da68ac90f0f5a0e5c7c04d0397821ac42628f1499d300f401d8628993f00844a84c43877e1dba1b9c4ab09ad0d5e010867d06e60d5c5458a1b188645044818b55193e30d43908db7180a291264fc90316aa2a74549876d0dd630444b489a913c2118c482890d178222f44b185990b2e31860318ac9112a2aec2848fcf0bbd0e1e5648809070e2aea62bc2991091311e2ce8fd498870d5c50d8a9300422a2c4b489a913c219f4231863b0e7a242c481890f171e2d5457087ad0b5a29d42898a6716af0ce42d985b115561dbc3758e931e922422555c3390b6616c41df8ae90f9224240f2828d05261ed4121891300950d5e1b980210c760d5c50c8a8916362aac5ab8a9710d61dc44948baf06112aae31d8aaa96af25944d289dd17822e1476d89e7190e0794262816d16ea3e2a58dc51b20dd2ba62d98e9290d70edc8858b99029a206e44e8c0486af0dcc010906b0cfa18ec36f8ae906ae21ac68444e18eda249c3dd8b851252231c76d89e7190e2c0c262828f02da138440d8f8c90d726f44c2886b067627c439e890b15d61fbc10489c30b5a284a435c6df0e7e4144482890b12062bac5aa896b0baa139c1df81910112203410881cb10c1212e482890b12062f045c28aeb16aa3b6c4f38c8712d61a642ea828f098a05b47944357a0d6118c19c83568fa31b7c684439d97822e147f243578dbe0bbc2b9873f20a2391c482890b120624344878b8f15d62d545dc87ad12d60d5c3ab87d100b2015c051805b0142029474e83e919da076c1be839d138a3df4187884b01960d040928b5e8fa3175427387bb0416083436f8919103233b43e8886086af1cfc4818b5512162bac4b58905121e1eb436f9051041a391c1ab851510d51f463e8806104ca39ea1abc5d50322139c5e0820b041a1b7c63d83b70f7600ec177857306ae2aec05180a513d20fa467686a706fa327c4e243578f762e1443087d106aa0d5c6438ec48fa3218c40c87d090d71cfc4828bc10dbe29ac4e689e7098a21aa574c021142e1b7c31d83391c8e254628d90708e53164c5474373804241ac31d83730eae1ca44f089a912d22a2c5498a31143614540378a669133311c180406f83ce0ccc39f89051782180c20689c7098e242c5758b8f00de243c3d6890316aa2f1444c86e915d20f044a84ae986661f1447286b700ba3ccc173809c92a33d2435b88e511d21f143e08fcf07220f8a44cc1e706661cfc4828bc10c061034199873f12162bac311862512062d544828e470ede139c0c88fc3139d1ca6010906b0c761ca450c8a2f1512271c355851514ca28bc50c83331512079c39f890316aa24145e28bc112ca26944ee89510dca22643b883c11c1e03641c8830491331b9437385b31131254639f890316aa391c3b78191077e16c444cc965134a27747494729804218ec28a906d12162bac3f7890316aa175415d86df188625ac2738b8f120a1eec5e28bc11b7a41ac2b9889916921ca44e08a0b144e246474583bd18f6206443188610fa31f44004849d0d1a1a543558f448e530aec0c884e700761b1c39489bd14221f140448c7b189e203406c802304211ca636382bb09ce3be41de89c703ce1ca244cd06b0a362262439c873082d21ae39f890316aa242c5758e470c461dbc48c83ed10d6105a47dc6e91cc1226636f896113b2285c5168a7106661cf479d8e471216240c1738b9d0b822bac3f7896b088e273a389c1e71db50dce010906b0c7615cc840906d120a242c5e087bb15d60dcc4f48a97151e2a747628a1f0e26429451a87ef12d6120c1aa83bf0d8e271c27387299232180c354881910c60fb47a2849d15f90dce28a863b004236f4836890517822e145e2889912162bac39487ef04121b7c62187bb21020edc835831f064e0d4c083837320e2321c35390fc913341ac5458a311436299c82e839303ce1df629483048e5328bc6308a88894f03d4191406580ca0ecc3cd440786720cec4f8418f94861b7c52240218e522a8c0c786090cda1b340108e5b11f6101a236c77d1ad5101e54c866d14420ce431d866b14ba1d14481890b15d6) (ReplayFast.packedGroup 6 0x2a444da8975144242cc0f3840d0a52045418082e70f31138610490508537054c1e5837a80df145483e804980de19e414d804914b22a6c54a90811aae24a45f78c3f1d45012614d806f0cf20084024863b0e7a242c575851b20f5012631d806f0cf20a6c892863b004201bc33c84e1053641ac11584e714aa2a4c024851514ca1cf4482890317822d5463d8c490eda1dc435586e70dca16541e089be8093295431d851512ca277453284130e7a24144858bc11106312435286ab180a28bc2ec8e7108ea1ecc878804889cf138431d802100de19e414d84e70e3a14543e8906b0eae27844b48a67194a1cf44828bc10ef91c7631d87d114ad139e270802100de0a6c83585150cf208ac31d85730e3a1cf4485888315d633a43dc86df09ce27342098f128f7324145e08b490eae27845338ca50efb31241488c9e8e3b146c280429b89c2008414d877d152a2a342f0871d148e1ee4494837314660b8c41143738d7a00fc82e8c1f0e4e0dca3dcc71d20751df614d84e100de008431d877d212a1c7635e803f1d2a01cc03a83730e3a415a3bec63b0efa1ee486f477d8a2a19e43dc863b0e7a240c5aa877d21151ee631d873d12062d5435e803f0ee20edc5ab84ab09ae1c9c3af47679fba1d9a3bec73d12062d543b8876d0dd6304448688bd0bc2242c5758ce9120a2f045a48db71472312465282911bf228ec2c885951fa90a6e14d851b20d10a6e01084e112a2146c83785e10c761cf448286bd0ebe1d94430871b13561a74255829b20ba01dc1d385ad147a0b8c51445018b5a293a270c0210c7615cc3be89450a022a342708aa08a0325143be806f0cf2008431d85010c760084684906b223a27744d2896514aa2a4c39e890512062f045c28b550b321ee488c8f8aa23b18ec0108d0920d62dd43b6877118221b7c37589e1135225a439e8905170a444488cc6b319320a3c3ad4d09a14a34224a2c5151289444e6db8a22a2233a941e087c4a21f029c05089d1088211ca4a2c945216d40ee6db8a4682cf059c81d50fd85ee14aa86fc73d12062d548858770a12b334c5204e1990963862845cdb71475334e5ba8db6928b18ec010806f0cf2251452d8a6b21162a3a64fc5910d6e23a42ca87c0928b008484790890efa18ec2f08c9f1a2e1cf4482890b120624345e08b851a062d5445e877115d61db415f8df9169233a44a24c9f80de19e42bf477d8a2a1df485b44e7920a242c48187bb15d62d543f7896b0baa0aec2738919087606443e48863167e31940e482108efb14543be484b8d660e343ad477d804245143be806f0cf218ec41689051216240c4258bc115d62d544b889e9152e2a7452d8a6b193e1fbc4b585d5082631ec3558cd29097164c5328a67139a25544254cd3857643ac794477d8a2a334c03786790c7614543be9094a1bb0b8c410509594d6296c845ca970bc2329439e89051782327c148841313d225c433f859121d6397a3bec63b0efa1cf281ec399189d1df631d859314ca26544e689550ef93dbe8728f6f002d407600f901c9edf1be481e4cd380424512661ca8f193f2a5c52d8cd314d522662558d74841b3ddc00b406f804201bc54a8a8d143a08343528721193e1af43698a9b0dbe43743b68929118e3314519800f0ec5083603780210cfa18ec84a88991986145454d8a950dbe1db44948cb32116231c50e8dd1041608345238a8d08c629a463d8a690dbe1db449688bd1252226c49589e5135a25b45c187cb0b2a1e843de87db1c4e0bac3cc840d088a14ac0d780da99873dbc5238a1d151a29a454a8a9b0dbe17844f289ad12da33b4494892b125e231c3e38cb30f961eb463d893721161fbc8278a3309ce082488485b313862aec5028ac9066e0e0c64648998a2a01bc54a909515361b7c64f8a1d004218ec86e8dd10eda082c49488c70f8e29a45468c7b143a27944d6896d180a28cc66181e706561b1c2068595189e14a444c50dd80de420284ac06f004219f464f9081007e333450e8a8d212a291c5c1905d146542560378c9f004219f401f8ccd16ae0f241e590e51679420628d9108a0b7145485b4f6f8a264422270ca9515361b7c4f2896d09c21db465b908a988f0efc6234c9f8a2a327a0d7c063159222540d74ce58dd2112431141af957614240d74c9f80de42da55cc209063d2aae1e583c91679258e4b18ab904a1277e51189c7141925161e0825119c9248e48980dc90d7143c21184d68efb24144858903170a340c5758b5504a21a6475d4357814602941f3406f8a2a0d5c010867d0c762aac0378a1915121df435e803f199a1cf44818b550ee20edc435824716ae290a3bec77d0d7e12ac287803f09ad1df654b8a650c760ce41848923120a240c5218bc1170a2f145aa8771076e327c1be8d050eb628bc56b81e70efa180a037caab00420d5c33e863b13be1af401f8ccd00de1cf44818b5512893a567ee8ad2928b25143b84c61848e29024a2c3b716ae420a037c6bd007e3334231863b00de284439e8903121a2d5445e894496e700546f44945937a26144a2876d18221bac2c8859520ba31841238281141a2dcc03b406f8d7a00fc31d8ccd00de0c24491890314762d543b883b716ad01be2f08309120a242c481890d17822bac5aa88bd169233a46fc806e999b1af474a406f8ee20edc2f086bd0eae19fc491806f199a))) (q (q (ReplayFast.packedGroup 6 0x5c00c88be807f00843938478806311e41aa803f20d6008431d85730f1220b42d085c90b9617143bd803105de145439e89051216240c486890f17822e143dd8aeb166222f43d68df902ae19e488b84e512e226c454b8a8f14d629e420a8a1f0b2a14f419c904f165e19f4564911f070d19f6355890889cb4514268c9e7190e1a9c76d802b098a0df40b6828f06ea313c12c88890d1e139434941578c761cf44818b3112162bac4828b85178241ac33e84d10bfe055c4c5912a8bff33345294157990e0df485883768063008441685c50b421e2401f906b0c76145439e8905121a2f045ae8bc5117a37e447386791b7a445c2ff897113622a3c5358a35082a287c01881568bff1cf44828bc10bfe423a473c73d12062cc44828b8509a215fc8958ccd1266239c3538413157e289a5d9c3911ec120b6010871b200211e22ffcedb0b26259a23cc021193e00fc23c8679105a16842e485cb0c7614548358bb31b7a17fc6de873d121a22f46fc8905178a2d745e08a41129a26345228a3b141a288c8738c7b006314a401845ff8bfe38bc459c3d315c917fe1718f3a88f3008464f85150c761cf44818b31007e41ac2b9851b105a168423c8cc3176622cc2ff8ccd951230fc53845ff8e7a240c5988cc30bfe22ce86e8a248bff1cf448688bd1bf2240c598890517821d5c666853d00022b34352889d0bfe31240ae84c5144e167c36388b297672b345d98fe6999b1cf44828def1451330e5218a3d187e28e2416c021105a327c38ac77f0e2a2b325abcff916ad327e01f882d20d6008431d85150e7a2414485890317822e145758b3104de25c44d889e9152e2a3c5248a9d14d6146c895898b0cf22cbc50f904f0f963fe4749817d19022d625abc77f1f9a277e38183d516b120b601f906b004218ec3c4882d0b42171428a873d120a242c481890d17822e145758b31117a09bc8958df912e226c454b8a8f14922a7453584150b2a262c41085390cf20ba41758447143e1e643e587bc905b00fc010878920d618ec28a882d120a242c481890d121e2f045c28aeb166222f43d6826f12e226c44f48a97151e292454e8a6b18f6146c8958b2f1f9a0edc4c584630cf2287c19c904f0f963e0c7498ac90b5e06c44498dbe93172a5c5358b2f151e31ec4f489b112e2296c661831b08821f3c20986ab0b5e18a415e90eb0bf909be886908f1f1e1a9c871403f804200fc390826f1a721bd435e85150efe17242e58523003243e21fbc017217109ee1e78953012509be01f80210dea1c8424486bd0d4a09ec31d873d120a2e147fc877f0b42172c1fb867913163e3c137498b9482290c2f089de87ef1cf44818b31063624145c28f8f120a2e1455f8a2284df2f6c5ac426b87a6337201fc51500422b3401086f504de00fc33c87670b92172c7b785212196005416f873107ee1444135807322691d9e37a877e84df09bc01f867904f6008431d87890e7a2414481890d170a2f1459888bd0afe1d9c7e685a10b9617146fc8f6f225638ac29e80390002148486580b11266443484783850eb61acc2c98a27065e2c5481b8ea4926730fc54b476780421d9c1ea8f6e8ecf00843c490ce84df008456680210dea09bc4a9869d04ee3f342e485cb0a46262a137c3d11ede433a01fc021159a008401f826f203a148c8658f6f0b960f547e6403f8cfa00fc01089330f1233343b3493384f618ec8368905178a09bc01086f516ae053466b80211a12245c29185cb0b9236f437a8c9f06fa1a7413b80191c5e37a445f802d126534267b783d120ed327e01089170b92172c291877b06ea09dc4c5c0192175245e0108727879a3f32137c021159a09bc010427b8a2a09ea1cfc0150032406412b8c3f11e509ee010898b0dea09ec39086c1073e1c9c424c7811ff24272393d0cd09621a8c68c8780891317143bf439f993e24f213dc0210dea0e7c684869d09121c9c13d801b03e20cfc49a472781ce245c13dc071215609ea244c0210dea1a74872839f1a1201c480e803f0e4e12247b785cb213a3f32244c0510cfa01c468c84888e4f342403880210dea1a7442480e70e9912260108fcd0f02353c6c98727091134260109135131609be37a826f0d3612c4866439f80420e7c64fc3a1029a2f921cfc02116ae09c41cf8f3496af1bd403b84ab0d35262e3c48c1e92a30f448568019128b005447f44898ade122206ac0d51589226606881288fa7217c2ea47b98bc21ee23e8c7d30ec51ee658781290bfd1ece36487648efb0cbc517471d877a0dfc171898a89cf146c29085231ee5111613c81d882eb05d40bb831087ef1cc4763869e80df411c56240498d7e2262010c04900422a4454c85e109ce2a8c0378a4b146e18ec880873f06e737bc482406f8a2a1df4037800f009200845488a9909ce1b4c01f875f0e4e135c24984bb06e62a7c1778a4b06fa2a8c31d8a6d0e3a18ec536873d121e1eb44858aeb120a2d7454885e1136a25d44f6867914420ce43e5904f0b2a39c462787bd0fb21ecc83f852b10c20bac03680db07ee06dc22283e307762aea3d9c40d10c20bac1748ac489cf1df4037804900422a6428a8fdd0da6148429188f911322a8c1d1910109cd1df67f3806e89cf28dc31d8a91153e2a8c39f890517821b1c5e2897513da29b463d85950f7a139c33c871d94ba104c89044e7946e) (ReplayFast.packedGroup 6 0x28d27ead11b144a37d44fb4e99944a3bcc4fb446d8d8611b430849dba0d62182126c9db152102e605c878d1baa02e4558851b04992ac63c68af6849b02e43c687151bca0932218c73509e61442126c78d0ebe1d8c44e86d30a4205cc3a8874f08621604201856d156213d4276824d091538ee86e88348173146c05c4d65947629944fc8a6d14ce31dc1c283bd19da06dc3e9892f066e1eb450883e503fa35926a7c1fd0f3532160fb8c888fbb422c35d860f0c2243543ee40b9990a353c54b8a79154a3b146c38a5b017241a47ea40b9990a29ac54b89b112e229242b98a3505c6353c55290731d8a36dc494892717de208c419859500d217ac2f68ee501723a626a7cc8515fe1e2c380820c990b42246428e3b208e3f5438a9095216628f452585ad1a9e2cb466150b3a08e38ec2c990b194be29b452683bd1b0d425635d860f0c2243540ff81f71b31321671d910d0e2a091c82d83510eaa164c043c38514be29b451383bd0b5a16642cb808717c6321414389271066339a845c6bb0c1e184486a81fb03e6366271dd0470e2a34843c58e3aa10307dc296507fa1d2069c35050698686038c07750478e2a411c8349047068603ba834c569069e1d52823d10d208e1c54123905b0ad2044a250c91b122a2d546a784a1153d416e2c9905794be29b451389f9077a3bcc71b8be2a08f1e2c3c18aff0e021c0c84e903507aa005485c503b86861d4280eca2f1432280452a8011866200427eacfd50f163fe457f820d1faa1e2c38a875106863f54606906b04de164c48a8a3b21ba289a581ca631606299a7eac51b1faa422480e8a49151e2a9483985e11b6e249c6f78343146940761a1859320753f5628d9089203a3f545248a8f154a41cc51a85e11bd540ee73f8a3b14c6297c51382e3077a17846ee8be2a06f28ec5318a5f070a16b42cc8597190a1acc043501da112146c2b98fd5149225c44d889e914d62a3c5528a7920e63b142f08db71252249c5f7882310661644034853905d20bac2ca80f5088e11245c88b190f3a1e6416787f90f7a0f5c76c838102fa0da412e87c89fab1c54886912b211e164c2cc859714da16b41c28c850d661d54043c955139a018c44a87c1105629b489585ad1b6e24bc3d6892d117a24a45f783bd21ee118c2b48e9513f208ac0db85df07ca142404382dc81df148c29089af1c9624d2060c0c102e203ba7c5c6411db53d865528ec521a13a565358a6d1422297c74a89f896af191c50b471da0e60c6a38ac51516ae00c438e87870e291c7601886690e393d4e0858d8293b728dc52e8a2113b62822654ca41145a2a4453189ff11ab0ef46fa471d806219dc7a9803116ae3d845218a6515322a2450c8a2f05c619d452a912d06fe0cac3e38ca911aa1af438e4f618a3600c433a803116ae1e347a9863b1ec231827b9ca0f120228927b0c5e11cb6091c51e8a391baa11042d6818f1a1d3d4e0188ec716ad3d3e6ed8a749d8f1e3461a4ea59d8a37d2751c041163137a62098a5c999b2e4407a8ccc82af00540ab4c7583b631d25abc515211214540188b57181a41f46f480310cea296c762851b1b0e29e26f4c5151bd13a562d68eee9cf7284c514832b05c632a25fcc41306220c3c06581db17f1392e0e980429b2719d46c94de9806219d428d8d93a21a142c1de90ef1b0f11046074d4f92961b7c5bc4b578a2a2d5a3e7cf4f0f9d342610483b71e552d5e84480310cd22d5c33a863b20fa342454e8a5b151e3b1485285d5125232cc83c851b22553426018866916ae164c6844d1985c60dfc6544d0994d628ec5338a6314da31dc3538c9c999b2ae47a94cb9997228da64fca570dbe297263bca670dbe29b25abc51500621e2c3bf87030dba3fe428d87830cd219d431d8b5707aa427481a82572032005447988bf11ea23fc220841318ed279e50c8a1b0bd2437450549df83fa3ef24c5c3d30f0924ce7178c551a5d245e0868c5e9213131473d482d945a1784517439f8e16361a16ac5eb0bda1e544e98ed50a710a76257829c841b277c3c14197832e068409b4031806200841d8820c852b13943c0420da0b600c4010863b052a24242d085c90b96171439e89031662083416a8386841b19ac35d882d041a0e7a16ac02107621c8416a4909922e0a5601880210762008414a80310cd617142d0863b0a2a2422110c3270116088485549098e7a240c598857f2256239e61f90888c1337843a242958062008414a83b18d9a2b3214ac0211f9a008401882950c76182428d866b0e7a242c57583b107aa0f4c7fc877f2032005412b801700321b7447a8cc911e50ec637a86bb11cd0a561db80310cd619b430480210c761c8438d85150e7a242c481890f11062bac59887ad0afe239c1d88971136227a454b8a49153a29ac50f85e90672413c1ea83d316b2136428d912b126611047c185af081e2aec56482db04be3d24144838105290ec628a80310e420ec430486150a42148c0fb90ca876300c431d873d120a19b43048dbd221a0ec487f48e7a14e1a740d38614905b3ddc3908d3889a32f045c287bb09a100c60188021105a239c7e68ae516f9239e0188021105a1e2427247678f121d9a416c03120b51c9e381878089cb0f541e98ff9167911e61998982882b277401fd10f139100c6010803108f200fc2e485cb070f0f347ff8e4a82af)) (q (ReplayFast.packedGroup 6 0x1942e58d4916b200541fb40658f160bcc3c183d100ca2d62070c539088e1e6444687bd093a1aac34640b998ee299c1c987a51836321a043c4b104f20242032c78b05e61e0c85683d12191008603280871466291c54a8a690172008407085e10bd2164c5468a9b08da2a82070ca771546442454a8a69077a36dc493892917de14e46ed8595125e1eb42b98447106629a44d689e512da164443082eb05d22b143cc8c4f0fee0e0476c8369050609741f281b113a502e60328087146602e48208aa0817343d4032c087024e038404385e10bd201945118a41148a19a41a182952129019607080870bc202e43ee89b318b2212476380650e5219a41a18f2b190a13541144849944e411c558882c8fbb17a405c85c90b961f744168a3113ce38ba070c08701c2049e5178a651d8e44a2070c08701c2288c763910c81c3021c09380e0890b1f5406d41278172121409382459d8e2122093c9b318b216848238b9101ea068c62f84f109fe049c53c8aa51d8a278c034412797223cac1a190ef048a15fc2208ccd0c7618fc3aa91450ada32140938229103b07f43a6424581ea19d43aa85690a7a3e1c45281d3170a08a47c7824519e5121605c85cb0b9212143eec8f318be022c58c44859c5e32c439340e1810e289c3ee8ec700cb02e44278a630cd2019484a86bb2116183c3088f410bae109420e81f703fe3a540d18199012201dc1a7856901c204ca032c66914d60d0c3aa90b1103a3a546b281fd090a01945c5484f94d629b42fa90370686364c3aa47dd8172172c2e488f3031d0a5640e80ee810f021c5348a47216615cc17790cd0b262a845be87030f120a52399cc391411073e61c89fe810f42cc2d08573010e1cdc39989a514ca25945398a430fba0dfc6f58a99221636dc2ca8929124e2fbc4198ddb0a720d9c1b283f51d623b640e78de68fbb4224399c5e10e662904558910c8e671ccc2f485e105de1f74558878d1a6a31823eec2ef198e091c33b8d8b109e45143ee8df18b262a726c5c2ef20b63d82663ca3b14be29b41239057077a213c6c38a4c8e67331c2e585c91bd6362a269c73309a61cb26f5c78b1562375e6ea906a9b1723cc6acc59316b1331e2e585c90bc2425c531818f13cf103c3934087a166021c52185a113ce37ac54c49e78b96172412b88f387a61c9a0c7c0150032063a393c78b0e4d213e2b4804f0cf636bc2eb81a3033235621a8c0150032005c479418f802e23fa043d0b3010e16841a88a4914761e345588a41109e063c4fa8df1198628e445284130c7e2f047ce418f947628f4525878d138a25344c6832d036e37543b1818f148a0df43b682f90fa624a469a83c1077e231c506867d1d25213e52485c90b9622cc697440f8d76429a1a8d0b306a2021c2d082ef081e091c33b884f13ce1e346f249e79bd62a92427c2ef1ec2212612385ff8f1a34d2207d0b306a2021c2e485cb0f16103c3348ab10ea20d24427440fa166021c1a882e30b420bbc66384a11b1621242078a71149e0dfc73d440f8b42021c17183511b160b8c1bf89e7134217fc529896113b2285c2ca88a5115222b4220864706562f144418aeb0f5a0bf44dd840f0c522e8c6278fbf045e375c3e249e78f162cec177875f1baa279c35288c31ee6104c7194d8b94f23d2c52d4cc78f16172c2e4884f05c61e2c1bf8945198e285c4ff8e3b1c01331e61e883513cf0bbc3af8dd50d4a24044f34c3d86fe0b8c61c893713e125163c58d34909f0b8c5038b5906fe37ec3818cc68f530b5c7244351810e29ac1a8878d05de34d4123435195621e345318351094229344248a110f52366a424c78d109d128633a85691a410d463c6837f05c627e41968d351c9e2842043c757221a021c2c982e30b4238245364087810e17242e585930f161bd43c086f517b6212481a8944810f0bbc61e824720b60d442c9875705c6128413782ef048e021c6c54c3d8b421e2c87c85930cd21d4419482e314be443c6f2899512aa27341c289f9036e34d461e8a110b32165c7908eb2a21f111c6534c3d870a20f45e287c7117a215c48d85df07d22afc28182d7187943e6171875704de208c48d50f7989e1ef4562880301a20bfc181832b03d943c61dd8ee4a16702e4534859301720bbc55085730172291c85990cc91f7190447d406b8c8201aa1cdc6e7073503be28d80ee9ea7006c7a9455387a6154a806c64f201940160d29004a0f318fc83c50e98d7a2b3205ec2e7017912263828489005e2f7c3bf85cf015a0b2c35190a7099e023c6898638813b190404e43f189d60fc20d7cdf9035d383e3728e0e96470cb4591406b96c201aa5b6c0a516d937ee1968dfa9a8b2d846a24b698c9e2da217cc44905f1154e3888552a01f193c8075005812e4012873c63d0d313a463208e908c1701d4305504f8bd2413a13dc70d04f507762f681dca1bf18f43a14f8d8a6a0eaa08ac333022912b604d84ac897b12f47c640c78a9e031a345c3fb0d15434e1dd81b11f4d434605180a507d12266361861081ab03442c88f3303c222640318c4f111e0352867c3bf0dd61dca866c96d135a2a545348a7714662a8c88482e306fe0ef46db8929124e2fbc41188331bb617ac2f690d30b2a3b647588de6a19716b46ab50bb95e632c457a50b3817213963c484e515e9422e35d90e4a0d302d413350478b26) (ReplayFast.packedGroup 6 0xb522fbcc29002d05be0b780490cba33cc6588c290bee005a679c4fb09fe18c216ac2d506f5333616482cd0c6531de565876e82df012432e8cb118ee05ba201c403165301cc594416f82de012432e83cb1979331e2908523195532f6616808f160218ca0b7c523009219740b786fd09fa18c422b8225012905be05c80490cba32c4614816f002e1bcc0a98f4706ee0dec0eb8cbd00e6100a65ecf2b076932c629180490cba1484655c043008a18d264fc4f909ea325263bc22509f9088e815894282df18cc11181d702de3c5a62cc3471a8530e65388a9120e214e2616c63513de18c260bc4f909ea18c227ec63309fa18d25fccc9f14a90aa6154837496af17a43474b3b9676294c5ab8a88852f0b8414b82a106e92c1e00f8e3e9607407454449e78c260a9c30749e38a42054c2919077012126ce1e6878292a331dc53248d992d226a44f085fc916b25844d089d90bf90b7e16f821b04a921c639a872b058e0b82427c6a71461012628d8048909332344f947d19faa28e2126ca4b14da28dc171824c8ebf0d1c6a54729a1b225aa154c2a9076915160838c2c88db1f443af42378082010c19140e18bc218fc5fc40659fbe355a024c04922563b1c03240498e760084032823700923b1c2a2846d14ca298c5338a6b142203843208a6d21960d0c1ce892688db1cec010872905e61e2c7fc846d04611ca60328ec7009208dc39d802106aa42242b987288a8b08dc0328ec7009241ac2a2884914ca25544e68a6314da31dc5338a6b0f4a1a9c49489270b2e16644638cb3170a1eec83c875b04a22c0c1be87bd20ea21b40ed83ef87de18122a2c78b0a8921260328ec7211215cc39d802106aa019411b80491d8e34d43c587298e5241ac177859312e22a9483989b1153a429471390cb1252249c5f787bb1bb614e434780bb088e073417647298e5241ac177859312e22a9483989e9153a429417c876d1c4e1aac3548929124e2fbc3dd8ddb0a72165405d84470f7a313c3e68889039a3192024c73b004201944248279109e32f437b801702a60de40248d04909f1be413b8cbc90930194291852100863a8a3fbc6690fbb1e2c81d47978d9e351a11bc23700c91c7603881ff101508de3348343190a08da33dc50f091508de1a182370a46360c2908040846f19c41a684d4810f34146b7831103fe039c03b406580ca19ec895406580ca021c5589088810f1cec01082370dba021c80085c90b960bcc118c08b18be3492043c2310b261cec0108065046e2ac436e8aa5214a1aec8458f770d361a740438b5885ab3d1c13e423780ca08dc16a8230846f08c411b867b12521e946c6467b95620192329c447116918b63d88c4f0096078c12144e7880a11c211bc23100ca1f7431684e70462164c03282310ca6191c33d85f515622fbc563889b172a0cac3e387eb00d241cc503879701ee25bc06b81b70b2210640928869046e2b141728cba8ca719ec2fa873b15622fbc44d90730f2e30fc4b785910ca6106443888d88c5b08c403282d58e76008416a859305e61e2c7fc8b590b96083457f44e78462139c032871d0c5919ee5588bef0cf518b6118889b172a139c31680650b262ac45f7889b13d201a48398a070f2e287c33480f901ee14e44b784050892273c0af908489cf1cec01084e700ca1fdc334878b1bc91fde39d802100ca08c416a87eb0b26281c179878b183a3fe407a8b59079a054c1fb47dd9562411a316c94500ca08c4316871d95622fbc2c9867b81c61c72316c231128a019455885930ce22fbc44d806920e61e5c07a840502be32ac104908489cf0bcc3c58ff91c5e11b62e583d10f0508c6032873b004208c453242d58f0e3f6a118ca27156229ac0708a6d0b5a08c449487a518ee148414a8523217108c607082310dba31dc35d908b1eee1a6c34e818f010f148c043423199662fbc3e380e114da16b45588a6b072626544e6895506aa15cc3d28927125a24bc5c287bb117a1eb455f85990b2e139c508832b08da191c52680e313f206dc79089131b12177c6e282d904620f040d782d509b618b2236ccb317de16b44e689550bea30fc2368a4d05b6038c48989f889cf03845368bef0b5a30fc526834701c6139a236c7c100c6207c474888f0d6a17a46e8896b19ca3d142238c6481c30bcc3c58ff901c2063c2e58782853706c42ef427b983a3c0c29e425d84ba05547d541138ad219ec089425d8e1a09dc13d84b10d4503861e7895080cb1cec010806501731e3461340658536097403280b9151e29ac53c90730b2a2a5c2f089e9136225c455284d90e7600842b985910a4611b48528a9d0eda389c494892705ca0b9c5f787bb01c102e68958593017111b625786f70a422c1c04a40b980ca39fc12e873b0042299453180b9095e1bdc58390c087ef0c8460b832684bb097414dd047144d0976032825d151e29ac53c90730b2a2a5c552873b0042148c14d892921962a7414a852111f90a6e2918a6b0b22178453c89e9136225c444d87c717de3cc441180690a720b9c07a8447158a313c29088fd09460c84194834918a214a43cb425d8b26097214ac7710eda0edc36e895284bb019473f873b0042297c5328a630172148412e8927170a2afc352852321723dbc13c829a84bb2f8c3d283b70dba148c4a988fe824f15a471640658e760084179878b1ff2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c44b889e90c761cf4482890b12062d74441865f0caa19842bf8f77151e287c652886121ba164420987cb05d643ac29587bd00da1f643c9804701b5063e27284030a2a00c44aa89cd132a297c5358a671476063c38a8a65212e165c2cc846109a20cec386c32f067227e45138b47142113461c287411afe269c3579085177d1186535826f0e1a298a0c7c515044200c437d878507aa063c23084d10e4f332c11290c089a32e5c6a444618caa19846a444038a2a139411080310ae640041e686dd0f061c6c37d87010462417c0a98727003e0dec20183a108c207540eb866310162ff42b784d106520cfc3a080511216123457585931e051c9e0a983d106ed1c365c388c489cb00c4272822100621c3457a8af307aa427481a801511e91c36386803115e61c9a43cc73d120a2f0463d890f0f5a242c57583390f963e0c031889510a6413c749485392062cc42d78f5d03011c9e39385e900620884429904121762bd41ea8d2f06e70dcc6174853879a2bd2393c0311eda1e2482090bb13b630ba14cc29904f91c460fe834b061d172622485c88e1b00c45b74181921a22f44818b310b5e14f40c085de8e13087c8214663820a3d1a2e5c03d007214fc4cc45c98b5614e22e2c03d00723e544cc457b88261924652801303b6032c7be447b843213f2165c41300250886018898a83f7202c0fd8076806314542e485cb006208846a580488443172c2e480310a2a063c6ac80310b92172c110825716fa005c6c9801510f2214c01a85c5203214540c785a1046234bc8208e2f05c630bc197837f120a240c48790d313d62f1459887ad05fe14f429c80d10892338407d83b90fc23ecc73842ab9c5e2d8c5b9422180621bec7244031855600c4110872684bb00e467042218a2a012438685cb0b92171416782cb197a222c3518663190500c628a85c50af644ac28a85c508f615ec155825d004200c4384908904421cf43a086430c8a0cbc6f88f61144908862d085c90b960f4c4818b310a7a03d411047098a2a16842e282ab04ba00841e985cb14ca29ac51d87090e7a24145c28f8f0d4a3dbc85547098c8618f43228a4d14c6284435d901d20223e6c4fc8a270a06312c0db90288af743a4155447b8b8a0aac38685cb0b9240dc11387090c650aae2e485150e060aac02487270f16197416782c516fe18dc269847b18490aae2e28515055622cc89542ab8e22171428a857b0042239c01885a11166313475182ab0e821cf46be86451be332442c98a1f203a281a6becc910672280480e8a1885572414481890d1afa2cc445e90890a7a37e46f88b5d172a17a44308593017603d41558a4905d20f4c4e9832101f20d045034ea392aa27344ca8a67212e299451d8a6b134e1d0419c833b142240744fc49a7920a240c5c28b310b323e3c35786ad189e218429c82eb05d2269a626c51511661c442e2857b00421c0c2d08ea315ee39043a08329189a319a57bc903211237c42f485931f39276e4828a2f14860b8c57b89da89a32734533909714ca29ac53188c5120a18f42684ea392aa27344ca8a67212e29945138a6b07260cbc6178d7f12061abc3568b310b32313c410853905ce0b944d3c4471589239e28a85c5134e410489585150b42171438889a7208215ec0108ea311ce1cf489486430b26296a473c9031662239c2bf4ea394be29945268e958c86438269fceb114aa2b963248a888af70f3c2bd49a78b8a1c4428a85a1134e008469f8ae50b263a8a572c71100621c0c2e4878909a60b145724d3f94be29945268e95144d269e38885c50b4214541e78d3f1eda42d429185c50e0640e44d38e40a07314547b685a10b8a1c441e78d3f12062cc42e285a10b260c6a4d3c21b134d34fe5348a5f212e29945268a270c8634fc2208c2f01ea242c5758f930c5135f64818b310a7244aa6a4ca6914ce28ec5318a1114d60ce41c28d7c985329a45338a631afa29aa388c711207230a42918d488e2317142e585c90e2242aa06ac0d515d90876333821c95f71d0407a8c9a8af715ec57d90aaa10b2b241dc8ed4a0eb3c547c78a8ea0e3048c4dc505b9e7e1cfa78ec21f1e39415e13e8f3493171c0c4c550398cbe00c281bc22707b140ae1e990f2a03b0d1402782de9df3270477c89bc9b4b013c6d24ff9951e2fc454b4e638ce6398a7efc3d32071279e32c89e69fab07dc30a4fab8bc643727ceca4921ba28d27bbca9d0bc62a3a7b9c6110e5e0b040d34f619d62190c32286bb1e82283a7a3c34106413c0e54b8a7914b62a747588cc89db3015409741f583ea1842758c63d0c86294a751ca9714f2296c51a8e95888237846174aef918a2bbc78a4b478696135223acb4708e939ee5478a35138e287a047c3d5011d1c26382870909621174445808f059200bc390869c8e131c244d582cb005d393e37d87849c9317242e580ac9c7f2a6c54686a7154138ee324864b141d38060f38a32843b087431b4dff8f1637fa6fdc6fb15fd37ae1e98cc09bcf178c6cd4dd1815e0c9a6cfc32b13e131362e485cb0ef6313488a4d938b92172c00c4bab8ac62eaa66accd50bbd36368968a429a9719746a54c2d88ba30b26c5c21f068e359658e8d428e131c243514d4b8df63c5a388c01f002e11743888d9e927f0d3c49f4d498e22024c22786309a8f0f3c6774d258e1e115c3184cb1812e) (q (ReplayFast.packedGroup 6 0x114045803102ae2c9412b8ac115960aac3e190250032005c00a802d031e2cf43a0890f0f5a24145e28fb310660bbc1158035046222bc499837f1dca218417f80b50f212c9632d8634855708ac0c78b25167900c63e190250456063c59e8019002e00540188b5916560aac4828bc5170a0cbc0168393157e2b5c43040318f86409400c8017002a1e2461a8e2f005a063c59e832f1baa00c42f18f3a96b71f0c8128b5180423d5a565c3b71801127e2db8c450a720fcc24f4ac184560aaa455c32f1c211f0e0c78b3d1656240c5aa88ab0f86240c5aa876b162522ae62f808b15961dc23e1c18f167a1f0c6858b2a8f87006400b80150b5a169c45541938b42343a0c0c13f035a0eec2dc80f90302064a0a0c2e3028203dc0668f210f8620f21ebc2e31719088e7b485b71a35063e00a80170032088c289901918be022c58c8e2f0ba6063c60680211a9600b47b1803113ae095c1a885e90b463d2a0c7c18f158206dc00a80170032088c289901918be022c58c8e2f065a40945ad8b5107ae23f25add025031e2b040db822318be022c58c8e2f065a1e345ac851320322d4619383b717c638dc8174223802e006400a804516a2197411143d7864e309c1eb4b518092275c00b8019002a2d420c7c349031d2d462c188fe831f006400b818e96571d0419c8b25865e0aaa589c019002e00545f18b7b1157406428d88aa92fb19dc3aa44d389a625f4151491780a2124222ccaad08b2087c32d84fd0e12341c6558d4119f2245a585c4990dc21a32553c9d5004227b24bec51100ea0b82077cf2518bd010e0778515068606e4077885312fa19746058559199e31e46ff8db3127e15bc5538b1d044a145c0214aa786863cac5c8822501ea25cc0658aa70fce2d54598876d18c61502553cb0b0b0e281c5538a1e961727f450a8aa7866e2a9a49fcf9114f103be1a18c790cba302c45980ef0ac224fc2908cc7044a1d4a077c34318f203bc4594af79b1e2a9220fca7d150a1a9c540429d94b6104c54741b9837219741a18c848373197457b801d164a302c1a18d8b083e377c6658b0b08b20fe422b82270ada0154307829d03721b4220fcb1315ee1c5c20f4b258a2e2bda589c65d20752bde32e903b0f1a197465585190a4622ca4f5c09b05c1107e32e860f0dfe1bf47a0871d083a107c00c805500ee302c1a1817515ee14744f54af7820a2bda0dcc10503722bde073812e93d7145c20e856c93c719dc5ad4481890201da4edc6490e7926be0ff8076934f087c595498b8d9a33c238fc4910a26146438f8b0b132d23e621385630a66032c30981db060923d65e882db01a62b2221fc43b087e2af2473c51d1c960c3a459ce6d0c35223e2c18a6a90f32b141c88c4e90a719946c5476798ea14aa39ac1a30ba51cae3d1887b0a7a14e4670800908991c9e2f08c988baf18f44628b5117d9174e2e980210bad1c960f8821704a51c5616c83b91d791c2e32c860e8aff145c28c88f88adf2a1c279c587154911fe076834f0ace3bc409c42c789a2183c04d82c708fe1caa268c60f09e61cd423fc47f1c3511ee3b187170ec911864838d5688bf29b46f48a9088071b044cf872c8557317c04582aa815b41141e980ac873f196c7a0436f8d5a1abc3de40318032005400b88f4804300c401085151bf6012214ec019185908861ff845c830320cc77240218a36008206ac6550c61008601885150302100c06a80210e0a1dfc14e847a81ab100c0c0867f0a2a0884018857308c211ec38584af0efe1484845829d0a463ff41cf836f0d4a1c943918d8108be13443a08905170a44ac06a84e59f1e4432268c3291b7a2c4c4d740d594d627a44b889b1152e292454780d514690dbe257870b01321a8c0d3852306dd035646289031662242c5758905178a2f0448685e10c7a0cbc171837f18aa165406a429d895e2c1414e89ab08d618ca23dc0310442060428a846119ba148484e83d521790dbe1b7908c88c306040188766815b411438283d50159100e0c08221079a3f444f18230863305141b541818a2a13940c090b684ff1bec800423787aa40d40c7c015046d06060c78593080600c40c0871509ca088454b84610e021e1418c88c5185e2a3c13f8a34863300c42b9822109ca14540c7818114f2100c52484610e021e141db84d9153a2a5c38a8af70b22165423d827f8e3a430413f81f7190a0c640ec4487867e135223dc5e9120a218417482eb120643745c28bc1136225c44f48a8f0c7a21e423d90751ee21aac876447b920a1eec206847b001a2254429447b881a00343ca888f157612f413086e315f91186272822116b20f542308c91185e281c3318a3488c300c411084e50a2a063c0c0840316b20f543c187850e3e1c5c36e8a97153a1c544858af715d6198c2b784611a66441c0778327067e082450f8645213111863078a9d152e17a45478f030c7a2c9424341818a2a1394895818f0b26063c2728403044200c437d878507aa2d64393851508c2088401886fb0f0a0f545ac8d2509a21d0448787ad120a2d745e08903121613641db8a9d149226c44b889e91eee2a3c79d82e305d60ba42c8859508f6314c50f87cb1ce2313c3de806f0fb210344db852b0d4a036c75e82d705b21cbc55d8503030111ee23d90c089a30cec1978339140e28d450f901708f6040a230ca9d1492) (ReplayFast.packedGroup 6 0x28ac20981e71da6230c6d98cde88e31e3461380450cba19dc31d8ab10aba16dc630822f145e28645c18a4280632c0c2938c3f114a2f141178a2d148227fc171832d006108be61f88a915d6220c4528bc10882104c2f085ff17da11c4588822f167522be73381b72121227e35e869c9093169c530483d82461f4607c89ce8bff17847a54569946e2a445258a2107ae2a622aeca71147a28a450983d714e5156e5298a251472283c1eb8a5489a3298c51d8a1114ca0f5c513427b808a1974126c5150091042649b8bc91de5022e4578a28808b2ac43c68c6b0d7a309c61a876306fa17fc3a8874f06520114126855d0ad2022c3b48c611a2604245148005147904263b48247144628ec63889c5131a25344fa85ad04f6035c07b80f9060a20d441e8b55166220845ce889f039e14e417284591575022e2ff878d186a1d44635874f049a15a40228329184e1b5435e86a51562022c0108c8105c204248358cc11b9a370c73489011c4a29fa045ca3715222a7c52585e301150936022878d0e9e1d442ff8c35184e13441a4856d156212d412644d1808a1e343a883290e9e17fc635876306fa30d461386bd0d4a2ac43b4855b1a1615843e88ca909a219344248a2714ce379c51d4849882638cc466883f0f5a21246c48c3d13e91f463e88a4c9a171e343a883491a15344e5da85e3000a2912685c78d008a15b43a7455b808a1e343a78c271bca156a59dca0d05c6282a2adc56d0ab6146c46a455b877a160c51d40458f1a1d3c3a883290bfe31ac44e876306fa30d4613815d0d7a1a9455885150ab2158c2b3855b008a446c48e90830bc6235459d8a291426366c51e4b3b923a0ef41e08a23138a26344a68a0d13ea342c42c89290e96244c2c284c31c7923561de8a3e8ab717fc3c68c6b0e9e158c2ac85150daa1af43528ab11a2637045388a9114a6320417088d509a61b7437d906b1676156a689c5151a4a344c50a8a21141e284c2d18c8105c2235426986dd0df62cec6888a189a27145461a8d13146e28a46e78a251902193417088d509a61b7437d8d11145d344e28a8c2703ce34bc5258a3d147e28e46898c810c020b8446188d51662134c5d286fb1485349683585e31a4a2a7a697c9011b36297452a8d2599021bec5b78cf309a501163b48db3008a1dc2685c7c703ce349c6898f3c9a0f2f8c5094045865224a4493892f0fd620cc3d689411092341c0228d0b1a2728343268a389a173a643268ef313e1341e72e8a4090932124511404590263be43e388c71e7a430c0f081e903ce38cc17183671d3201144c284110812382a67cca1b141e41845094bb5976a28b2670c781034a1dfa663c0150ba61c0c57f4cc1945a2904045c2e3011523566c28af2902b292c1718a368213320437d8b6f102a00540d287808083042402044d1941628344f888d514210b1e26882c70c211e5e33587969957384c5934c0794361a9c50b48798046314443c830497b716dc6db48e3980e2f6c4718014990728a46e785ad004228da63cc01f21010b1e163829f05c131d6170872e98c7039c1a0831091d723ac35c4c31986221c262fc47720b1313621a8aac985b03d41114c0189fe174a5ffc9af061d2cce2d680f516652e9e35d8e308e6713ec0d180148aff198410f8b9706520d1c2bf832701ea2a8c31a8633086a1bfc0868f9714f515fe5c88b97068e2a8c1a28a91146e23fc54f85e3043e19841db86350c6634ec525837f05c6208c4108845106a0d9462a873304b2076c53681d90afd2e5e10f86611ac92e4610f8661171b0cfc5becb1d20352dce1a2903096d7007c3a94b6196d62a92583c2790c1e2d443458d7481bf048c09280b301bd13f627e86350ea642fc5834b5b8dee1be400a4b598c062b8448585270e862a8c0248dc688171e542058ac896a31a7427c86a0967b147428d84cf8d3a1a8c26784b29673147c28e809096570f247d7462f813218ba592c3d1079e0052589cbdf0f063304580c5cf00292b2e13c837895831bac1e1876e949f146428b809113af109c73149338c22183c0ff842900ed1a5e32d84d48a47133c6898696812b2d844b040938a461484048c091012a024c00a46978d2e18c22b8c5330a2615c247fc21f0cc23c6237fc6ff0dfa005247ec5b71509230627b81511ff62c1245fc4531b2d22be4fd8a13149e297c0088a708f870d0470247918d9a2e4a389cc15165a3da222cc79507da14aa1a8c3d307aa3c7400a42578e12116410f8aad1602068419142318b6e2ffa0e7c76d057e1dc20dec5b71181063e1ea80148117208441a803185de0dfc17e8031187a259a022ca15126e29f2018c1cf14c500b60ad81bd02f500663c683a30ec5005e3a984010c6900563e19025002e006400a804502ae095c045823100622dcc0c78b3d16721bec1a880d50c9e22fc3a18905178a2d6c47e8789005a30d4717402d8f1200b40f38ba705f90aae325871282af022c0ab83b718be0c9a0abc18f167a00c45b983390c8a055c812874512062d545894157831e2cf40188b730c8a08c43a18157120908c60188b73031e0ce459e41578462006400b801502ae22fc2f090411c5e00b44304157802e006400a815711fe00847bf415782ae08c65a88b5882af00c45b9818f167a191419c874512062cc44c583510042275c01acba5075500c600b8019002a))) (q (ReplayFast.packedGroup 6 0x3140cd801c8dd330443748fac905f2c7418f45bd8b7a0f043b84489886a21fa00cc48900311dde1a48cce8e0b0d0c18f8b19034233da365c1a101e515562aa8a3b002229242c38515147d08060e982008aab149c008910c853716cc14d454d92360944494854c8a5b361c797808a8a3f16b449485990b7e3edc0e785fc89d713ac15987c489cb10646b0850887530ea4228c1f70a310fc62ce859b189e311c261876e8767340c87385fc875f03d459341158666045418083051ebe1cdc14989c684df0ccc3258e730c06419472f829315ad06ee17380d10601022e2f0808a82f33a3c1f8415b8eae13920acc75704dd05562f48b0a829f04bc658414b8de6251a072c7050d35024607280908267052c048412f829e0242085c10b0121043e0aa80908193032404840c381860242058c0b10121007600e81588037006c0ac40f38036043a078ca1f201a296a016c5130a3e2ce428e86cb06460c848158e4b079a427481f802d12ee239c07883af15e60eca078c4510abe1552016cb390d960c8c0eb8321213a00b407883d50a3e00841e6815b205640fc1db8217044a144c11780f3037605e409781330abe01520bcc02102f239bc10a8021105e1d042f489031b9a437451590bb0857161c51a417994ce280c5228df5146103c63628b50805b1b2c19083d50a3e00841e68323167240ac81f909d0a3a392c289807302f20c3c1d784510aaa157c078802c875f14b421586150e42064a0bcc6cb06462ce4815903f064242741e6851f0a3a392c0bc831315e60eba365cb390a3e008408686cb079a2ff40eb8ecd1ab51b2e41e8b390a26041c36587770a2628ec0108dca8eef043428f8107018e1ddc80987848eef2ce4289909d0eee27e42c98af3140d1dde0108777107e28ac2c38af3146920fe1718ee08eef00845798776907b144c1178a69004239aa417ca2f152a29945008e751326290a135c09b012e174c13547d1809e2aca3d4ca850b4629e23c6c1b7140d1dde6b38a6a8a33146428b80908e9b3b3c6df473981d61d3231bc5670ea9065e1908137026a065c07481ba8bff069465e45bb8ac638b22b4c34712f915762ac8fd28ab706d42ef454da2222f8a2a3c55913c512d61ef856300a6156433284b48a0f1bfc31b44d190a6012225ac347043e3c8c6198b6b053e0812238c04300910f7e1a38fa28663087c31b427b869a2aa2122c3d1002908be289851b002222ca10ac1bd1b3e27ca0dec32d066e282a0c9c5cd15e1060659c85bb167902e659c80b916263c9c0c08cef002a089475b41818a3e14742a685cf0eee250a05ccb3901721de40a0d09d08b6325205ccb3917be4272022c0cb13bd00c62d38d56805f12646d14019805e1c1468e81a51182174a008c01104f6011433a865d0cee18ec3c680310a6a12d473280b900320d0c5e58f530ab22d3c49a8a4d142228ec4fc884903b60ef40238337036e42443b840b9817200c400880450cba19dc558851309a100c63c68c27002209ec022865d0cee18ec558878d0062050452089c5129a283451f8a43147628f42f08e1513ea011c19b8ec71446430c0c0856903261d8c663837d09b2168c0db8ba5011622944568bc1178a1fc42a38ea71079060602384410b6e06f46888be9148a1b74407887d0d7a30643d4847282830044022865d0cee2ac40a08ec709a1050613d80450cba19dc5588ec7028229f450a8a7f07ae28aa0a0c0311d8e1e3470a80450cba19dc31d8ab10aba06044b28a89134a2864500912d145e011c0f38331107620fc1bf82e3171e1ce40a090531832179c75582d90429060655880450cee19740188ec70aba1e3470a86750c761104122876306fa064c66384d90e022bcc3c085a1076e30fc45288a9115a20c45e2888315d61fc43d68415045e11c45168a17008e0cc40c081b70b1211cc1ef850705b20b6c45a4471888217845f68471141625240238337036e1e4c092812301661f42238c2e3105d08be4ff89f1126e27ca0c9c44119c20f5436e86f515ea41ac0c9408b8882343461f4031808a19d432e86771562156a008c011008a1e3464080311f9a2bcc0c7403180221e3405c822f08e212d429380450cea197433b863b156216842b68bcb0062022a117c0110f1a17fc2388011096a011432e867715621e347638349115e08bc2ae48af808a1974558878d1bad08be640863b115e110446686dd0efe1684653822f145a0b8c52048cd8c7634442d08fcd15e608de84e8236915f28bc5448a1914860cac68c44718022011433a865d0cee2ac423888af0ab73b1c2ad48af8f1a17fe4d98349079a0c840d18ffe88e3004425a85270f1a309c022865d0cea19dc558878d0bfe156a070cb551ccd0046022867504f62b74293827b008a19743c68011003211c42c18a7f150e23540708adb1b0e29ba070c27b003228fc54380450cba29fc33b8a150826149c4fe8337068625ec07081db06fa3b4c8318c8c8bff15b45e544718032011432e8ab10f1a2a24548908308e239946c38a7088e32ac400c8a4104f629f40228677142e197431d89ff008e285c4ff8337068625ec0ed88ae8023149c13d8ab11bc61e342388e6504f6011433b8583142a28ac00889fc88e3149c13d80450cea197433b863b156217fc2388a371522288454c845f03ce0cac2f08b588bff29f45378a1514fe) (q (ReplayFast.packedGroup 6 0x441b5c9e50c960ce418c80a501421cfc4858b8f0482082478c42c18d3a1cb420182c105c10c6618c865d0672279218cc3190cba279218cc63b014a0284668890b171e220c12082090c76028405386f30cbe18e477389c884cf2a948528ff883133a0c637416385de11e41238163045606240148c67170a0b8c3a384c915ae218212bc4050a65058e23c81630ade2a8c5e282ef22020e220b1cb850e8e13240c482910052319c41982e3077a339c44281630f8223a443082910bf21a1c35a4189978a0b8c1c58303004e349c6338833170a1d1c264816b04ce17d418c87a115b21fe43ed8257066a2184343836506d6062405a83c30289095e23c856f154626b46338b8507161d1c2648bc505c60c0c01382670bea05ac18c8ad9189e1a94693832910660ef41958ce7110a431c50e8263016a2a54054866d158a087412b83eb0ea50c665e28c5505c620cc5c28edf08f215bc1de8aa2850f0cb406e4267978a0b8c1c58303170a05ac3a384c9004e349c2b78c6710c2099c19a80cd135a2a347b5903c84cf0b8c4308b850e8e11f433f8bc507160c0c0b584c9004e349c23c856f18ce20cc1778267151a26845488ad906660a1c76f8dbb11fe0dac54480b50bda17ac3ce879f0ff21f6c40f83190787162c06e4267970a0e2c0b587470992009c633883305c60e6479687a10f821fe43ed881f13c6099c2c58b850b3a1d1c41982e301a221840a281890acd0c661e183c50f560c622b3cce7110a159c3d545fb8b4215e223cc587004215bc6d8832f004211e45c2859912ba1d1c2648c67178a2c5414882e303b6268c3528e8115b223dc53f4479804215bc6338833178a2e141c582e30b0e2a0c4ae84790b321d1c1cc8c870992164c56487c10f7a209c40f87d9065e315417f85fb13c61cfc5d68b228adf18dc2b78b850e8e11f441988050d4a069256bc291204230f20d2c78b181a1bd43c083b7034a339c12c869f09ee144c66346378c6e019c6d448058c6e39b22b7c56f0c6f019c0108b4e8bff33cc2ff456f80ce1d5c2b786690f1625143a88de5065217f65e28b1503b62e9c1c582e3166a319c5c28587142a26744fe8a810e8e16642648ea71c9a3aca2b3c0830289019e4198b8505c62afc1de86a519ce096403385f508fa164c558856718c229922b3c515170a2afc3528833077a339c12c80670bea11f455885670bea2f1417182ef06aa31846c645678ace157633b855c8acf19dc1718b85157e1a9441983bd19ce096403385f508fa2ac4442816309923b7c3b48c6717821d5c17783551b6624fc6db8929125e2fbc65987ad16023f647768e99088218fc7eb85e1057a150468b8b49133a27f407c85fc80cf2e1455f82e310660ef476f84c918ce22140b18bc500ce2cd43e08b1519ce20140e181ed04560012033c2ef06520cac2c986371422085450b856700cd18de5c28abf0d4a164c196832910660ef444281630992339c1718edf07161d5c33b8b5f1826044c31b8a6311662b5c0244b5f96be23a435a8f010d0e208a56bcaad0e122b5c1fc8e2098cf319c638c587154d319e2c989cd014a028c1c583bd07ca21545aa8c6698d7159c2b44c678a262f8c4e84c618bc22182623c58713a930f62fc8f0c98670d140574875889a21d420b45e78bce0ba44104c07a2621d2419049018d5a24025e4ce910dd60efc771468b834e026c3454b8391321b0c83f860f0d16109420e809b034e13e25bfcf1916b3089428c4b4f80222d8483e4b3d95622a6259dc1b7066e048a594c5170a3209e427c8b51165113e634e86a109f212ca594cb2916270dd41e583c900292af607c80f715792c0e5818cbe9617026c04b85d31a8d0d461a8901a9607109c28c81d30c252c061a4863695e33bd47334ae79f6e2cb47e24ae5886a35a256ecf051ed11d9e5e08b5d0ece180a56dc34f032923461a1864111a12b5e32b860e9567156428d8e6c95631bcc34e4aa9881a180a507c5f51b4e18f447f8a9893e316f43e284c31e21278e06e800720d126ce6668cad0e5d264e31c83270e1e063a046c0750dae02324bec5a115cd0b4e16990d692ef33846338014928f27f406b8a6091a30e7446889270fde34242ea47838e02091612287828eab159c23e83491c2a333c3aa81270f1641ac31d867700aa06544a389770ace0d243aa863b197228bc51b87cf1d9525de2b383490eaa18ec23e8abf123632cc4bb8a91045e41ea4bbcabf123632cc2b383490eaa18ec3d38a191442144c67c494794a6283c3d38a248b7316e407c853c8c530f046b642bd8c520af4311494386823d621fbc19f07ed24d62e68b0092031abc6ab85d51e5225aa473c56716fd233664a8b3886631984198447d8eae11f42c38515083d212628a816e88fb164c424421d843e3c9432f8d431846068400a86ff058a0b7c10e847d0e5d23067588ae4915f0d140838c228d4f1abc35388b4909f17047e5484994ce1a9c531447f907a0ca423f8a1f06720cac71f8a350086049c02a8195107f0124459447f907a0ca4603847f06720cac71f88490086049c02a8195009220fc531447f980e20f419486a706720cac71f88490086049c02a884f14ce0656075856708fe0652427c527009220fe2c5841e907b20fc6038337107921264278a2c907f287c19b8a06907b280c35389fe818b03140cd801a818b) (ReplayFast.packedGroup 6 0x1884714419580f201ec02c807d00ae016c03389bf014a028401f89e50c8a0a9c15589e90e7e242c5c782410412243c3d6890316aa1dbc0f789b9076e06544e08341063d07be03c807b00b201f402b805b00ce26fc01f89e50c8a0a9c15589e90e7e242c57583190ca6391c05280a1171e0904105890d17720e2c4bc80a3127217ac09180b30a6e2b14311896b0ffe23942f086b503de0bec6bf4319854e01e403d805900fa015c02d8067137e00fc4f28645055627a439f890316aa1dbc1db80a50142242c5c782410412243c3d689d106d60c644dc436b938606544e0431980f201ec02c807d00ae016c03389bf014a028401f89e50c8a1cfc4858b8f048208244868bb90146130409142ab80f201ec02c807d00ae016c03389bf007e27943228b21007e279415589c100f201ec02c807d00ae016c03389bf0c8a0e2403c807b00b201f402b805b00ce26fc050803f13ca191474e81db01460c3c18a8341019626e45de8744855701e403d805900fa015c02d8067137e00fc4f286450456028c17782ab1216243c5c787ad1df21b3457442ab807e279403c807b00b201f402b805b00ce2fcc4df42a7807e279419c807900f6016403e805700b6019c4df86450e7e0aac01f89e5067227b415389e900f201ec02c807d00ae016c03389bf0c8a08ac485890f171e1eb477c86cd0c1a2b52155c9ed054e41044f442a7807e279403c807b00b201f402b805b00ce26fc322873d007e279419c82a71382243c3d6890d1772242c5c7807900f6016403e805700b6019c4df803f13ca191405280a10146090410483e7076e0c7c193834101ea41c2153c90f0f5a00fc4f28333032908ee35d8e791ad61a6c266800e807f00fc36c41958726434201fc067045608ec4e0803f06520cdc4dc812700aa06544e680490b16275201fc23b1382019c115803f21a20d5c1be8385076e27146368f2b03a608a404d82c9162500fe11d89c100f201ec02c807d00ae016c03389bf10b2217445e803f0c76191c4e48c0b0eae0c642b1811d804222ca01fc88110261fac4e0807900f6016403e805700b6019c4df80a50142028c74e824103b608241a18b19062603d4065811d1372049c4e1803e847701e403d805900fa015c02d8067137e08ac177832b0726434442c8813047622d43208ef884770a9c4f083930656434442c87c710261d5c03c807b00b201f402b805b00ce26fc5d381db1d3a191c11d89c8854f0e4c19590d110b222043e388130eae01e403d805900fa015c02d8067137e1a1c35286a7047627243238e9d03b60dac5c5423b8cd223e441f406780ce08ec4f282ab03b6016402d807900f601f402b88b50c960ce41c5423b854e016402d807900f601f402b806711b200444f486a7002227a402186871381019e2b389e508de0aac0ed8747037227041e28067047511be0dc832b138108ee3a381b9138200444f48657139208ac05280a1014608ec1048cfb09fa18d421a846f063215642b088bb139a26e43f58efa88df06e44e0801113d2195c05080a70e9e1c5c3078393080a434442c888108dd019e4f6801113d2204403389c51092311a3a3c01113d21da4638456786720f144e4864f0556076c1c543c58ace0aac3a386590c6a365c36e81d30df627b43a989d1041227940ed879f0b6e0f123cfc0a501421db44948813067208ea3a9c51b0a2627542c189cc8acf159c4f28747802227a449086378cb237f458187171bb1159e15581db014a02842b389c103ee0ce43a0890b12062e3c5aa823b041211544e88ccb07b21b744f6874b0789159e22a89d1086a0aac0ed80a501420ccc70b890b12062e3c5aa8b31047614fc10480f519960f6436e8c7713d90aae02c807d00b601ec02b8079054e23642b389c10c6e27943a389e905561d4c4ec42ab8666079c32582ab17c23a723a9c63713ca159c4e083330e8e27a474086a5213d1d1e2b389c10c6e2794199805900fa016c03d805700f2387c45a81e70c963a745c7890b1e3d18de31b86d9802227a231bc56713820a9c02c807d00b601ec02b807911b218dc343c39306563e64868463780fa01ec03c805b00ae1a9435386570c2117e600889e48acf159c02189e48bd70cf42f58bbb0e8517ae05080a3067a04922b3c05900b601e403d807d00ae18dc45a864b054e17e44f485eb11b20c242b3890d06fa2ee418780cb0142028c1948125068226e231bc5eb01960284051865519120ca43a0890d1772202c09280e7137117e619c85eb0196016403e805b00f6015c03c80a1014617e445a8309121a243c5dc87ad024a26e4557860d86fa43422fcc0cb0142028c3a0890b121a220c5dc81251372039c36c86150c22101431d86591e2517ae19c8741121e1eb47aa90d08acf36b439e438986fa2edc868436b880a3c4a18cc9ed1bf216b455989d0854f0e2415389e90632279419c836b13b21aec74081db03ee0e2c32789c919e227342c583c5812627521c5c38b0e7d0dae1b5831980860a9e15383191d0a276218cc9c1071227a418c8f1904120f141c98b8f10b60cac86843c583ce0294050832b04750a9e1158911078a081c1538ab088071aec55843c58456244418c815f0c1a2ac21c5cb451d390e261c489d906321b0c1c58c0507872264361860f20fe133482e438b84560c641c489d90d8622644888ab08713)))) (q (q (ReplayFast.packedGroup 6 0x4bc01d803d179a26843a0890b15d608ec4c2864519d217a447189a88477028c4cc83450059086e4d6833b006e00e40db821a808b028c4cc80451672090411d898484830d142a2423b867208ea022c981008a261419e823b8c8a04bc01d8037007a1d0c4858b8f11062bac1208bb117da18ac16b89a913421b7435d872d0e6219ac4c8850308e501164c0804513120cd401d8037007200f45e68c4b1342242c486888315d62ee45d881211352035c33686bb132a33c44c8815f0c86139a022cc91121a2ee419d803b006e00e401e8bcd024201144d041ef8d9e35ea097c35713621e2405f89ad03de2614322812f13120d5c4d8836b13420e2401d803d136a08ec4c683a30e7e242c5758bb11ad626a211dc0bf136a26b40f789850c8a0dac4d0812f1312028c4cc8357136200f41aa83bd0e5226a41e18b390e3607dc11d41ef81462664097898906d626841ab89b103de26044ef80cb017e0e244d68037007204845dc890d192107be19f81ee871326b419c879113090dae05f89ad007600f42eb435786ae26541b580bf1c0d0dae010858b13390d5e05f89ad01460eaa097c357136a00844ce8789025d0d5e05f89ad01460d5c1d5899486af1da405f803d007626b41978bcd13421e3c17780a3133200e43a0890b121a2bac5dc8bb1183a26a44c082c5130a091c322898d0c561b7418ccb3904f2300a162c34503dd0a9e2d3820b8a36267205fc0a3045e2662053c995002202962c989b0814702944da80bf0f1602fc05289b50146029c4d0863f132200447b189b10b262652053c0a7133a00e401e80bf0b46150c45687f1014a26d405180370ebe261432389910942068659d8980817f26b4053899d025e028c31e89a1014a0ec44da40a58146029c4ce80a5007600e401e85b70a8622a44188aeb121a2ec44d481a1135a191431e898513421aec05f41a1814e2674008812e8147029c4ce80a3025f161c4d840a3814600444d640a7807200f401089b5014e26b42d685411062243439e80a7135a00844da803d007216b42a08831121a23144d0803b11522bac5d889a90d7602943228985017f3d046178988814f186412640a5807600e401e863b014e26845f688d7106202944ce8021136a16b42a040a5814a26b433a8991007a00ec31d80a713422fb446b88311749029e05286691359029631d80a391462b1a050c65f184a0b145c4408f843e2e3203ec27904e204bc0a484a900ed01ee0088a8280af23f453c403f80ae279401f807b049a275203dc08f0b0e27a201fc05713ca00fc4de80a113a201ec03e83b718b10286047803f137a015c4f283df13d2015c4f285591241023e02b85f880fb028c053838b17a62f8a03dc03f137a015c4f2866513da31c44f487871a6d01e659c81d30c21016e099807680b30c7c619832680af015c4e0808f007e26f405280a101461d0402c890d121e0e2c5dc87ad13a20f9c1db8ea91372049406b8513139901660478df680af015c0478357014a028c053890d121e22f43d685df21a20f9c1be83b712861f0c4e689d10b060e2202bc03f137a023c05080a313720a9c4dc82ef011e028403c80a300ae01644e480bf0c920c6429a8743121a2ee4092812301be02cc68f810080b326e401f89bd067e023c050807d00f601e402d80a300ae016423183c5034226fc86f863d082a2414485890d13a22f045758bb9024a048c059836a834326e401f89bd043e406c80b81a11e4a082a20ac2ef011e00fc050807b00b6028c02b90df0c7a1784482890b121a2f045758bb9024a037c06587d50fb60c4c403886703b6180c20b800b088e08445f643c59372023c01f89bd014201f403d807900b6028c02b805906ae2414485890d17822bac5dc88bd024a048c06780f5202e26fc31e836b13a237e41c5c5a3071316b4553436b80f201ec02c807d00ae016c01f89bd01ea405c4df82ef12f224e429a810116c61f843f2820910023aac4378bed0896002c1f681eb0c050d5e04787408633023c05080a70826192423a8742854f27644ef80cb17ad086e5ea8122817f26e4047803f137a028403e807b00f2016c051805700b2272410d901b202e068407a8cf701e6048c05f8bb913be243445a86490e85086e4e4808f007e26f4050807d00f601e402d80a300ae01644df8643082a221c44187f11216049486f80cb13be2762105c08f007e26f405080a3002a404410d83b716c603d41ab8fa10245023e01f89bd041627b404789dd043e3ec2047c20b13da008419789c1067626e415389d10f86270c1e9808f207e0bee57982ab8a2622ca153c20b154e0cbc4e08329007e26f405180a70b46177c45d8bef175e2e9446289c9032a2762105c32f138201f403d807900b6028c02b80a700b2082c4e885ad0bbe22ec45b8baf16aa0aac4df873d0c760a9a155c03f137a32d480d42a78146029c10589d10b5a177c45d8baf065e2704194803f137a231426a89d884170cec4dc8329007e26f40f7c5451671065633984d480cf24ec0f88518807f00fc4f28339054e01e403d805900fa015c02d8067137e00fc4f28645014a028c15589e90e7e243c3d681950dba1b7c4f090d107ce0e141db89c512a607bc59c89d083df0a9c03c807b00b201f402b805b00ce26fc01f89e50c8a1cfc48787ad032a028c05283e70ed602844858b8f0482) (q (ReplayFast.packedGroup 6 0x294432387cf0a2629ba273c6bb1651048e33481b7058e285419b8a7f142a1da439d834318162e046428d831a6229bc6d980f5008e11040918be90fcd0b1e163846994c20fde437859315090b1e338886f150a11a44fe8347090e2e045158a6f072638e41db83ad0a31085639d886b0ebe19a46f2903b13fa28ac334874f0ea20ca450a8215169e1cec4ae859314c234c472b8a6f1b660fdc55f86a5058d0fde1c981b70b32165c48d8915123e1f1c5f78b55117a3c8471581cf0c523afc273836a842b0044334821514de395c459421580222a1410a82f3070a33ac4fe81b70cd21d441948d210e7625743af87f7142a28ac2c985fd14c21fa442b88b91a622f444898ba30e2a3afc06982db066a165c10d42f38aaa0bcc3c1877e842b085432b85ff171108562d082150aaa0e1e1e6878109fe23cc1c381a307ed08563af8a150e76257400886691a421fdc5428de5145608541c2847913fa164c3f48857117206dc5308ba30e2a244c76785df1a6218ac282836a90df1cec03d486b80f62a12433c09b012e174a42ec0cf00d9216e4778356904f388c308481d836e0cdc59d9015024900be130825f005d204669182a290130dec16482d4900f109c4cb44d38f162bfc26984f1054520161a787be824f049c02a8ada9003222410d412d884e249433789970a66293c09647ff81361c0463a47c9866a37223d5d0230f56037a3e2c3cd1ba22f923dfc0eb0f7d1f0607583410f7f401c28c46a38e0e1a8a09ac0eb069615940278f0f02691ef6369886a802f14642898225002d1446075881c886321c421889eb0a211ee63dc85188e8f10a43a3412d825a01423dcc21916d51eae3ec823a8f4b15cc53c87a9063621fc37d87a3886a03523d0ca070f1a011c2c480de8f3f19b4243418f87a6063a3ceca211cce2832001c0030dfe325c00a47998cd63ae23cad113146d1e1e1f3828b09f91d4e2b285328e9328ac6ca8a3e83df07f419f81ef1add1d1e36786168e572a8c548905115311ca65508c8715191ab635786ad04351bb653b91090b46008454146d994fe30fc52846cb87223e0235acd6314c91a9e1c4821a8d0f0cd410d403f807e2b6201bc037007e2af2339c03f1201199601b803f13e100be01f8037005d09be01f826e822b00fc01b811489d700fc01b84ea8a9b00fc01b854c876700fc01b83b28a3f00fc01b851e87e300dc01f83f088b300dc22c440b807e00dc2054635807e00dc43c443f806e00fc21f462d807e00dc455449f807e00dc24f462b807e23d2306c037007e1caa2fcc037007e3d7a2f5c03f21d90dbe01f836e84bb00fc12e45d7806e00fc87b45cb806e37ca2e2c03f1cbd15be01f862c80df00dc0374567807e00dc70c4561807e00dc3dc41af806e06ba2a2c03f006e3aea2a1c03f006e30da2a0c037007e382a29dc03f006e384229bc0371ed5130e01b803f098513f601f880889cf00fc01b8e54899f00dc01f8c44895300dc5b6406d806e00fc0364129806e00fc094409d807e00dc04e406b807e00dc03544a1807e246223ac03f13a511ce01f8e7088df00fc01b8e0e82f300fc01b817888b700fc01b88fa88ab00dc01f8e92882b00fc01b8ee887bf00dc01f8ed4801b00dc00643c5806e1e721cdc0370f290e2e01b8798871300dc562436b806e00fc55d4357806e00fc3e44335807e00dc3e242fb806e00fc3d142ed806e00fc3df4089806e00fc04442a7807e1e82120c03f0f81018e01f8062847700fc3de4237807e2b2210dc03f189d082e01f89ce825f00fc01b839a824332dc83c40bf806e0bb2040ce3b1ca6285a03fcedb151e29ac7bb829d0c05011650e8a8d152a3e2c54d403d86461b2c18f403b8d4613dc2674039948e38a451e4037806e01fc4d6803906720cbc19d89851312019c4c0403980fe26b401b83ab1e122b1a01bc07f135a01144d280370072265401d89850102260419d87411216240c486888316622ee42e58121025e032c4c4821f13be405c4d0810d007a264437f9008810302fc01d8985008a26944818b31115e172a01ec07f135a00dc01e8080817f00ec4c2807f135a01144d28661017e26443a0873d065219244d0832f09aa262205fc03b130a01fc4d68741008a2694330807f135a0cbc4c4821f202e40747928748807701fc4d680bf168201fc4d6803b0c9e264431d8045134a2cc42e581a188aa324c59c40a78dfe402a01dc07f135a171403f89ad067200ea052cb7516f500ee03f89ad0e86265402289a5007600dc4858b8f047e076c05389891dfa387c052412f806e00e478340a7814e26d4097898d12062d541de82a70ee104be01b890d177200e409787c3034104be02289a507920f2c00a845b0dfe233205fc07f067226b2053c9950042160c4ce40818c923aba03fc0a7017e266402289a5006e00e401e807f136a00843c58dff133a239c19485a3130214ec45687f11ca101fe01f80bf133201144d280111362020403f8039126200f42d68541114a2fbc5c289290b2e1e9409789a1008616644c4839915920e4c4768c870dd904be00889b1008a26940dc89890ade15544248587133902fe00889b10b0e082a022c0bf0089028e6408934808b086c4c089ad008a26d401080a3133204bc194832f067226244c281070f863f7c11b893505f504be10d8981135a028c4cc8045136a) (ReplayFast.packedGroup 6 0x2a3c03d856314b618fc1c38aa50b5a022a058c1b70c7e16b419b804717d222dc40787e710fa3b3c28f81250f2603dc07c816b041601b411f407b870e2a942d6853501c62a3c0308a970bc2015c50389710f1a15a450f864117920cdc03d80cd117622dc4098cb316aa2fa467290cb17c63edc3b68b9b0c422a741b586751d6a20646058a351d8a2d541aa82950a2e02c413481dd08e9033602b8a07070e15a450f833700c22a5c0718a8f0c821e3455285ad0a6a177c28180cd14b62e6c0238be90fce21f409283f71dd5033602b8051143e018454b80e3151e19d47a88c0b080a120c769407b8b5a230c4658b5517d222f47db84410199018602b8a0701c62a3c1c38aa50cba06f450f805100c2193452d8563042a257c1a18513146a29e40848a490a2a146403d8225094618cc6a086dd185908be261821a837b015c0718043096901862898387154a015c3c69073045e118c03088c311962d5445e81cf0c5203362ef8ecf09b901864b880e3151e015c503822b00a20e1c552878d008628d40de848320e629e411785630a4e0d240668b5508c60424524876d0c52139c030805f08de2a74282c2950a31139e314876d039e13742ef88bb0f8e26ec17e8391047611bc43685c51a89137626e87c886030bec44a40cd916e20d42ef8ecf13760bf41808503072203347a8821b080a14dc301434988c61cdc57383490c06180420284c71ea20d3c2818cd512dd0d2646188cb16aa2e7445e81cf0bbe3b3c3e4422f8cba005a02bc5150eee0d245808513070e2a5c31d80e3151e2a9453c80570cea14b452d40e38a9a14541c3807b0a8e1e341178a0714f2038c52d8669154a139c2438343190a010c50f8d83066e011c07a8adc89cf1534282838700f62a941178a790a8e281c51a8af1149215340719073152e0c6c5f789292196139c54e454d845e151c503866901c615b4605812d946a04b44594547870e19a4580883f0086362c2a3450d81660972096c387154a143453540e381c604b428d88b2825b144c071c12d0c6e038c1a18347070e151e12381b9916605bc52440e3870e04b40718a07154a257c53581b9146a22cc286c16f1d4a1552096c12d0ac6012430d412d8cde38b47fb8807009222cc2b1812c870f0e1c010850d0ac622ca286cd210cea0e1a269c1d304510f5e1e68952870f251450f838714b6143453c80210f520f5c54b831b0c8e22a457588f309a61b7437a912287af1bec6fd886709a50e1e52d850d14f200843d4878b0c7619dc334865d143e2a3c54b831b0bc22e6c04588ad1a1e08243f886dd15fe0e1c2aa83d7146a0d0c58c80f50a3e281c76488b28a3f011c59d450d8f1614343808703126a0832286c78b032625da27fc09707a20b521fdc3fb0c1d11a60b980c488a7034406c86a684ab011c38a825510390fde0658256869f1cdc17282e70c06003443943338666079c5b28f1e869b0d14179c10306450a8e1de8ed6853f090441542558fc60d5a10ac4530a1a123a0efc253053e095209bcdaf0e6a174c0cc8136834b169c6da81238a262982050c3951b8a35fa04fc65f0df602841514091842a024450a812314fa0044542809f1456069420f87a6834b024450a809f1456048c53e8011150a01ec3c582150dea1e040d283cd0aa9069619589830f4e20d473686a51082069204fc04314fe048c53e8011150a01ec3c58215012228544ae834d0cea2944179855517960d0c1a789fd013e29bc2ac88b2813f06dc19b83850b2e166404f885911760f8c1f487151d7e0eec16d8686813f110402381b7066e17843f588811966027c59d8edd0f260af40ef8036869f02441a6867500aa004456d88b285e7010c03d878b06aa0e1c179434d8fba01ea10ac123012201ec50a8a7d0c9a29447b18468824f05cc595407b812208542aa824707ee2984048807b13fa0d3c093407b969e048c53e873b00f62a140218a7f042a15540488a1512ba3bbc4b18bc904f716c42d985970b321a1a10ac73b00f62a140918a7d07ee29840488a15042a28ac0f3839304f62a0420f87550bc6321c3d38051123618ec32688c714a234c4302874f080a1c7a13dc73b00f62a1410a8a2b07262d3c0918a7d07ee29840488a1512ba09ec2b185bb0cea0d247fb874f13fa1c7c202851314de38e41db8597069a29fc37989530a310d361c9832b03ce19044b18bf70a3d09ee0488a151456048c53e8a8514a219343d386a5165108565a7873b00f62a141fb8a61008629fc13d8a81068616ec10a427b8122285409188d114f908562898e430a3229bc14a8b2d0db1024639d807b1166024463589fc812334d42a68a2b00861534515809104f61462048ca7f0a9a28ac0888bab00a60d3410a854714de21bc5428441024629f431f85e112ba19dc3c58725169e36cc04887cf1a2e1c1437584fe8a9b044409182ef0a9a12d453f454d8aba29bc0918a7d0bc22574008878b150a2d3c6d983931c720d1c1db83bf042a0c7c31f84411a2e13fe104854d19662fb210ac73b14a234c46a84123842a048c3c58b4e824711a43348b010cd211a427f81228a0b19a427fc637002d048e234812313f90b1e4888c8e824721bc16381230ed229fc1238555150a28ac2738a8109fe1a9455f891516aa390c6ab44ff94fe21bc09182c7142a1da4123855509ce2a042f486df19e2))) (q (q (ReplayFast.packedGroup 6 0x10a4205815f0e363f6c1da4275950e09d454286bb08d2138e0fb905d085239e213ac091150605fc5b3817f01222a0c1aa8163145609d439f890316aa144c53788d517c509d62568a7f01222a0c31d82b90c7a3d8450a89d714f9055e0b9801a807700ec37a82748077007c01d81d512a628fc0ab84f70d3609d43c084e30d921d747f9846889c71a9451f809115062a140bf84d5870a35fa13ac5130ba1055e00f803b03ae09d42568a7f02ae068c19344ad815a12b41db809115062a1c26a874112062d5459883ab1c8614e43b984350dba325226ac09115060ca41128323163a0eac72180f50c763a22256cd41044a03d418f832901222a0c1d58e431e150d260cf84fe815b02b42d0807f14de02445418349150a05fc3a08903166212b4268c0f50a7912b61a488b3095a28fc1e68d410a3112fe07484b58caa005a256c091150602b41a48a8502fe1d0448787ad120a2e141aa847914563e3c45984ad076e1dec74d801913fa1f0420f44ad869202b403f84a51a8208940a8873486930d24238c78917110d261e6834885e711c417940ad96de02b411284a58a3222ca056c27f147e1bec5b78ccb150a29f40bf8385056224145c28c871f1e2a0435280ad111613d40724471a06a115c31c446f831a064429e446980ae28aa1f8d09b07e110be628852b098a103410d838b05ce3a32205cd050852114430a440386822e640608f7c87ef2c4c1e8c46906f50ade73084f884e30adc1c3407d82fe02443a18a8280b709dc138807d002a1294256805a870f1a3c34885ef097e138c400849c85730244541864f0c8a192c5288a7f01d229f2156c6b1046d05fe0488a8302fe0ce450a417f9cda05fc0488a83067608d603389fc8317178437483b282ff0244541832f145505861ba837b074e031205ac46906e9015e1bf82e306aa0244541832f070e2a1c46a816519da36dc5d4805707c60f847e784eb0faa0f3c4828bc510660bfc0bc8ee5036a06dc604405786fe0b8c42c88570f8e20cc17f83651dca0ae40c580b502c2015a0b2c37f05c60cbc4948927125e1f1c5d788330f5a315417f873f06ca3b941f18fb307c208d40b282ad02fe20a21e7c091185e2a0a1c3c35501222a0c19783870b421d044828163068e2a121b9ca3f120a058c54283730b420d1c0488a83065e28fc171837f120a2f1417f890f0f5a240c5aa8833150e23542e083e107c63b940b284a9016a3b421c3c09115060cbc3a08373947e2414481816316aa2a146db8a87069328fc3c4809115060d245c4878114fe1bd454085e920820dcc51543498f120d2461a8a2a8693063c1db809115061e2451f832f06fe30bc481890f0f5a0f8416b820b0d9a1af453e8fab15010d1e57a8af3031d0d0e29c8a6e83bf0f340ef42b181221d04541426f8a562982129c52b21d6036a100c74112062e742cd868681d303a452784270cb2094c13786370a6615941a940e9949e109c4f386590c26094c1008cbf17ea14bc21386d10e3203a448b426f8cb22d644174253884e14640fb8612848b0224428423f8c863322110c6a50d8a35fc0768f54842b17845f682bd10b5082e2178af2840b0f441e780150e021af457984f70d3e0db43b041df8e02300439a819f200a3f1c19341dd96de1bec5c4833109f6063a0dec32909aa101a0c1c3e103060fa20dcc2b107d106b620186f3136500960128029048501260dc8a95035a01243a0890316aa2dec53f8b1b1b6d06e64028a650b2606e20d6d10b035a2a5c1a085930f7e29920d6c341010e1b5c6024049809206b48444049835a29945e781ad00922a5419c8791143106b6288880514320ce454a40cb819604560de8a94819708ac1778f3f01962f14482906c819708ac79f81ad09921a9454481e706560bbc4b28d8d1e3e032c4828903152e2f045aa8b3103ba29940dd81e70b2a09bc294811483bb25947b6876515320df417e8f3905ca0b9c30186290a2a29fc1d58e431aaa14f44c381cf12de00dc12e40cb89920cac78f890f0f5a240c5988905178a2f040f3896507261acc17e8f39060a0b941738603019605ac2fc8405081608ec53285330fb20e2c06e840907da29542ab8a731b12244c29c82d907bd06f60088a972252161c5328515012106b654481e7065608ac17781ad1e7a246c0ee8bc5120a1d6c83681bc83bb079c1958f39138e1e9c0deca950373004454b41ad95120df41c98a9700222a544e38ad320d5064e044882a82df18f47a482890e4d05161738142825b06b41e087d2822716f478d833482130e2c44640e3982e0882066c4130c9a26da058cd39032624d4122407f8aa624d202bc1450fea0daa029c011000b015c0588a0702260e1c552805300fe010c51a8005037102c6029807f008604b203fc053107d01ee2de81cf06d5018610b844480af015c02988b280af296c02980e3151e05bc2aa8061146a0b8c2688a1f0906193402b80e3151e296c1c3805309a2287c3268061090605bc2aa8a3505c60124535829d154a3b14195837f126e2fdc41d884515c20d9473982590d4a2ac2030c05308e1015e5478a9d1eee3bfc03f40539cfa018454b80e3151e01ec2b18a5b0c7e0e1c55285ad0bc2345c29a8b9b00ae014c50389710162287c33b810904120332084c3470a6a00f40ef8253040a2c6479583b7166503360308a9701c6) (ReplayFast.packedGroup 6 0x1f8c080827581622982080cc1d08e604041c78ea6843b00ec0bf8a2b079e240c5aa8629121e1eb402b8a3f17c61dbc5d48a6f0dba09d44fe80b101222a0c4ae821d14c109d60838b391a8240b464a421d865e06dc6c483e7071e0acc22a417f81222a0c0bf89fd06762d040bf89fd036e0244541833b007625745aa8629043a0efc13a8a850e82243448788bd0f5a2f1c13dc0a1066a09ec2cc8ecf043509d601d8b55043a0edc0bf8057147e2e6413a876d0dba0ac405783b700ae28fc5cc82ef0e920e8c0bf83271ab60b2415b8b990c1609f402d8ade856308741db8057147e2e64177874902fe0adc1588f7c856f02c4060427596aa08741db8057147e2e641778749074600ec0bf876904ea0adc0588402856f36cc158c1d5167109d618883210182066c561421d807618a40bf89fd00ae1dc43b78275043a2a1213ac1b701222a0c19d803b12ba1d045df890f072a1eb41f382b304f508760db809115060cec17787570e82243c3d683e707c613ac145884718fd05fe05888b30682015c7d48a3e82470e8c3cd405780761da40488a8300ae28ac0bf8a8502460ca419c833b142a27f41588275043a240c5aa8db7058a36ca10ecfbd01222a0c39e863b168e02445418a7d118a276c6968a7f043a294213ac0911506015c515825300e607f40f88a7d04ea23144ed8a7f14a2227410e42b181222a0c02b8a2b0e220c3c53e81f104ea1cf4462863b011e29fa13ac76912062d546db8b391b65094e0078c63090108b61a0800f18c62ffa110c2251671048e0488a8300760ef45d08091150608841c083bd0ed225746d985b30b62176c3a08903121e2d543d68ced07ce0acc1b58473024508861de8b43177e36da0bfc03b077a0244541817f040b0e145df8ba083db02c4459403b816229842c9803b1509060e11d85f90fb2094a0b0c1b108de0f8a058c1610a3100ee543803b04e902b62628416807700ec5428a87016202b2084c109093902c633f8057147e0f343c48af50162077c3c040ad80762a1402b8a3f150e2a0403ec6f50f1208143c0403b80fa39b401d8a80810b0b9c1c5407d84420e4c54380ad14fe01f453e8e6d01222a0c4828b85157e1a94042864319e22942042c091150624145c2859712ba166455f86af048220ac1b787d90d5a21347368393150e02b453f890f0f5a243445e8bb912162bac5e28527065e015c0c182fd060a0b9c06e81b71b122c7c82783c7010a06440c6851f035d060e4ae8091150624145c28599157e0dbc40185970d5e08dc35686a5121e1eb44858aeb12060e4c03e8a7d0bd239b419781db10420b9417381ed0712413c3cc8a510876188c7fa86e1045a060c1b5407d81222a0c31e8c87170e01f2138c2710b620daa138c90512062e145aa812f0ed908d654085e9150e16c454086df0ede3a1c34a896b21320aec1f9849d10c6128201dc03b0a3107ae357838d1afd06e659c827916a1069679a900104ee24d20b0c03b150206fc0488a8312ba0eac0b08a8502fe1d044828903170a2cc42cc8597034a14f429c81b90eb62afc1ca821b0476200c0f5823514f907ae5e0895d0bc6218405d838907da26dc30282b903d508d60488a8302c22a140bf8741120a2e140dc8abf14561d6c1be8fbb03ee14c407686d10c2906e64ae8091150606fc01d8a810756144c0b08a8502fe06943a089031662007c352841f19e21b6432a8826834b1d044828b850b5616bc0d28741121e1eb448287bb0b32165c2ed80a10436205c19a81b90eb208d41f384eb161a0e1a11ac2bf04e106e60dc8bbe834b16641c28f8f177e165c35783b9046e0f7a0b0c09115060eac01d8a81034a2a1c72182351206058211acb551662432c3b8853d14fe0edc07a8d40834b024454181a5075641045158f6d06e506960488a83208230bc51541618e8230bc11a8a2a8077058401d81a51456015c1e68a3e834b06948208160846b02445418339067608d450a4275a08228aa0d2c09115062a140bf8741121e1eb44818b31150a05fc0488a8300760edc2568a7f075609d453e863d0bc206947c48a3f05c628ac1c28e9b07c62efc4fe81a90a7a1b642b2834101ea266a13ac90f0f5a2414542817f02c200ec1db8275147e11e451581f70e723a6c4fe427584f242b435d8b50834b05841e6803a82c300ec1db84ad14fe0244541895d150e058413c81a5150a0884482890b12062e145758b550ede0a545d486dd0b66255c34e815d0d4a1aec3ad8a7d0c7a0ecc1478726844305fc15841a582c209e401d83cb16b6227a0b0c4ad14fe02445418a3f04ea29f4483803b076e2a1c0488a8317c60eaa01dc03b19ba0244541822114fa12b453f863d02c22a140bf873f12062d544828b8512ba2a1c681894f0756390c5f182950ace28fa0b0c2b71c8605840488a83095a29fc11088c514f905860d282b7150e024454184ad14fe088453e863d1216240c5758b550d7a1a746db86dd147e3fbc0b08f92834b0adc0488a83095a29fc1108a7d0c7a09e40ea8a3f150e149c0488a8300ae28ac0d2832906760c4c07589fc834b0244541873f12062d540d28db6856f1e242368c1f08d228fa110c03b01222a0c15b83b5147e015c51581f709c62a140bf822109cf3f3430844e38d86138a1dac2b70dea254a15bc01f04ea28fc4a98d5320ee05cc36282b700ea)) (q (ReplayFast.packedGroup 6 0x92c0fd42d189e21cba03cc3cd029e0c9c03c81d705920dc416a40f399e6400203cc3cd06f605cc0a7832701e61b441b982d1076624d47e680788767053c8158b3885a30f3419383b3071a0b441dac86720010ece1e6837b064e00840e98157033e139a1c6c2290df6035432a900109f6401478b4373879a0c9c10b8519004239b20a7c3cd0042053c1e88374829f053c1e6802106260b34800854f10cd0c4e16a827d00e203120a7c3cd004209dc139814e84ef41540ab414f81e6053c8008277021a1c0400a427781e600841e682b917fa0ca413b874112062cc449f80f500422c9c0114277800a00846d8414f800a00841e682b917fa0ca407a85a1126a36c4010874112062cc429e893e81e700141e6802100462a840a78373200209dc0ab827303ae24d41938bfd14f203cc07a8341068a2c9c6208e4084ef0f34189832710120f341898327029e008413b82c906ea0e1e0b9801d019109de1e6831306e640040a7801509f613c41c3837502e603543688276870f0dcc800814f002a13c427d83cd062635c406a827686270f34010831306e6400401088670216145c4594373829e0f341b98387071a3e7c16a438d8042031403881731a563cd21c3c3cd064e1c044f74373829e0f34010837302af0dd40ab837a86e7053c1668bc2841b0b9c10e414f879a008404c8097029e068c1fb9001041a0a6438b871b0c21053e1e68327029e4004802819f1f8d053e00283cd06420ca4193820915422a7436e8373029e085c6a08a1f152e1914467909886e71bec00f83cd06420c9c04b8229068a14740264319800a1b745508321064e0ca4270405b8d3a016c34d427786420c9c114824b04921cba12dc005154239ec6828be51e6a06940b88277062208a41a087c4841f310446241d18f1a1d32026c005154208ac503833b14f225c401080230f1a1ea43a08903121a243c2c485850b062cc45dc88bd0f5a16e429e8ca110fe177c07b843501162a5c61f8447011a142431388911126225419a83890fae1edc2f6820f04b6074402682e501bd022e37d833080a71d0413440438c7e022a008c5410af1001602983190aaa010c1238853002200121b7c0210045010e00880428563161c126c5150045010e0218005849a0ac4002402f8d1e00bc346435b84be175a029c02100a50d0e01082b08533075414c43199092014a189c2d5018a01c40b990568573075c1e88d5a80a70ac402942b78fe6086a158c587004508c61188c14826704cc1bc407b9e3601ea13ac1b107820f8a138c40509ad09be2aa8a4684d32d3c551421d8936125435341ed8bc6242c3e5890f0f5a24144218bc1120606dc38a83e3070607b4410835b05d60e2c24d85790b521694484868683db161411d41e18e82240c5aa81e70f3a07844818b551042178454c910b16f507864818b550bea087c330857f0b4e1db436e863282ff0cbc7bd40b19d9e086c0b5839105fd02462ad89090435023611b8f5a80af0e4c19787411afe16642cb8903175e1abc5aa853b046e18a41df82708047008c0f6403b8d761a74678869b195e412a011c091150605fc515832f00ae00ec1e7890512062f045e28b550c5202c453f894f1f6a0dac40c808d0bc2087433f802304de0b940f081d11e6609a2137c03b01222a0c0bf8a2b079e240c011895d120a2d5431480b114fe3ed404685e1065e2f340e08a6f0c7a253c1b58b5d17822084173839b07da180c28982f704dd07067e184748047087433f8091150602c453f808d007605fc51583cf12062d545988905178a2f043ab895d05621dc43b68621004609d41a140238c7a178419782e5004607840e08f3302d63dc426385c4856302340bf8a2b079e2414796803b0ed236cc0488a83016229fc046817f14560f3c4818b550c523ed44a78357167e0dac48787ad12162bac4828bc517820cbc4ae823504ea1b2c3b7845b042109d6104817f14560f3c4818b55012200ec0588a7f1f6a253c31483b710b60c9c18f822b1f8108d631e85e1065e3ccc0b781e905ce1dac7b8839b07da2fc210ec091150602c453f808d0c7a00ec0bf8a2b079e240c5aa86291f6a253c1b5881912162bac48287bb1782015c3b48a811aae1b1c3f78f45046902360488a83007605fc51583cf12062d5431480b114fe3ed44a78357167e0dac43183350f6224345dc890b15d624143dd832f00ae28fc3b48a7d011a36cc10e876f076e09d454085e9056227f40db82b703921fbc3218a51009a262c4a38124839308440e4800b18c90ade115864506a62ae43f742b181222a0c0838ea9064e285410486450fdd09d6361851d167206e44a98b071aea1c6c57c421d807629f404687691b6602c453f8057147e1b7436f8319150102360588a7f02fe28ac1e7890316aa015c51f803b0ee21db46ab83b70dba2a0414a86bd0d3a2b7c02d83771fba13346bc866d011902c60bf8a2b079e240c5aa8057147e00ec3b4821d076e0ac46d9876d0dba09d453e8709016214941638e1e84eb00ec3b482b11b6629bc10e83bf01222a0c0bf8a2b079e240c5aa8629120a2f145ae832f12ba09d47858b9d1e5a0cd41ab842f0fc6034406b80fa856714242ad859e856308741db82b113fa041c6a08b38856314d401d821d077e05fc51583cf12062d54314890d117a2ee44828bc512ba06dc5e3836b06ae) (ReplayFast.packedGroup 6 0x36f413f8a311aae019471382f9125224b405d889b17de2ebc45e853901ca23142ca8447017e288c174839b07121f843ea80fb01b60a6c295859109c902fe36684470cf240741aa80bf037e183c3cb8611083a3f740fd8299026509fe2af8a290aca289c6418dbd0cf24074194827f055203942c1890300462cc429e80f50d7a439400a83cb06410aa635e87971fd109fe3b4855f190619e43ca8929175e039444c8b8303e6024a13ec2730b26289c215824c847f08fc215802284ef3364512423f946209cc19d89f30efa36f4010910119720b1451490cb0b2624a45138cb3175e08fc0728a4f144909ce51a832f029d09b60db833b0bbe152c1f44005800a3b02135c0050e55096e00286ec849f00142b84039800a00e2125c0051ded09260028c288453001471f420f800a2aaa0ebc00518b9069e00290028153001405441a5800a34a20d1c0050ad5065e00283528303001450e4177800a25b20b9c00515350546002878e829f00145504143800a2962095c00514ed049e0028a68823b001451940c9800a2812063c005151902d600290b680d718a40e78334808b073c12e4019804243a44598005016a006487480450042008c03880c7023a032479f80e5120a2f045ec8021004619fc49f834300d5047687480b5023a0d0c026411d800a008487480c9018e0084011804521d2006405a807101ca240c598893f068603cc593804f0aca03d41a2819681cb1d04462832f1459031e02290e9003202d4063806701c903ce5cd80c481cb008401190e9008a02d400c80c70b0e0132063c00500420324010802300e219fc79f873d120a2f045ec893f0b0e01aa03ec44700fa194a035c73d12062cc42da890f0f5a242c5758b8f120a2f045478a1f0b12161443f8b270bc20ce42238f8901760274035818d1e92171204dc005154229245478e0d143d025e15b81428033006437a869d21d2008404b81d70949025e00c80e521d20f6444583ff09ea026c22e401980421b0404b80c700321c842918f1908d62c12063c097127a057435290e9008a008401180b5018e03cc2c38a49151e29e43d48a97009a18f42f088c515de287c3938f89120616141758b31020f25bc03640f3800a0322063c0050042008c02290e90d4a025c05a893d018e0322071c0fb088e0f143f240c78b0e05745248a8f14f21ea454b88c515de18f42f089030e4e3e2459881db05c60bac593896f0636131451a80f500da0d040738a1f1aba05dc18b40b5a1d2026e01082aa812f24f437a8097016a026c87480450042008c071858721d21a9404d86f520020f5c13580c719ae1c8c39086bf127a01145478a9715de17845cd840504b6122c027804c81c7161c5478a79152e083c43f40c7879a1ccc27d8327064200541148329068a35dc026837d1afd02d604d86bf0d4a43a402286f5161602d40638b251e2e1e140cf81a317ca23fc190837d1a0a0ca47208d7f120a2a3c6298a350906084a063c6f5016a03ca062ca7914b621fc418890d13b62a3a05ac6f50e42335a04dc00521d2053a04bd001034a049c49a407d857a1bba03cc6791b49011637a86bb008a047c28c804500fa0472022c6f50d761a6c022802100f219ac308868b02bd01e637a86bb0d3601146578f730c761bd435d869b013601e46578097008a412c3c480b50e7a240c59880210046161c18d40b58042008c2c387a881371bd404d8785079a1bd404d8785081e1aec34d8045034e184430a866b0a26435204dc6f50b9e17340c040978dea1aec34d8021012e132c2768caf096619ac1fd409782ae011435d86f50f12412a03cc0d50caa038a022c6bb15a100761e68021003a025c022832720560b241ba838706f5011600e809b079a00841fb827316720074010809b079a0fdc16683b4803b00141e680c506ee0df400e8021016a09dc0b98259057201e40638aa1151a38fc50e824b0eb61b7448d9001118e24d439a8151008a31a470040c780420f3400e80b505722ff4062837706fa0ca40b980f500f2008c0838341018e40043808015021a14941d5827d151e287c1278308820f001401083cd003a02d415c8bfd065209dc0b981d501ea01e41a98105020e42bc29283ab1eca416c380890320022cc42d0853c818b00841e6801d016a0ae45fe832904ee05cc0ea826d01ea01e40cd80c5215e01cc36d81711eca428438090010b4224d406384f10a4a04ac29987ff080a18ec124905b19360eaa124c00515422a6c54690871b4105ce0b9824917c905ce1e683ad068a031c80086dd0652008415c827704b2075403c837d02e60434125804d04fb11f46bf424b800a2a8454d88dd151909261e683ad068a031c8008021057209dc0ea819b02e71c0485740b585aa0c4c05a401d803a0f3403c8321067e0c9c10b827d0492092c0b99005126a077c16885d284fb1b6c6b882a882e70f34193821f00f2008401190010b0e2a3c18c8a9682af00140a7c021019336c4550401d800a0f341908329064e082403c802100460074114906b03ae356c0ab837b06fa067c80086dd01922a6c5468a95143a1ca432088d312350326835905b1e7e242c575862500e3161c54b401d879a00846a082d5019201c413e837502e60072038c3cd1a820084038801d803a0d2413f4079829e0f3419380791ab63cd4164827d00ea01c41e68327071a))))) (q (q (q (ReplayFast.packedGroup 6 0x9a413783bd0bc60474171817b10660d94342877482f709a41378141924e399a078c5f51eea08a2062c47d018a410453c40c588fa1a940628acd151d031623e836f018a03c40a08f75153a223c1b7873901d6076c07990650aca095a0a0c6a5028103c635280f0818b11f435280c501e318f40a040c588fa1cf44828bc117b21a940628acd140d031639e890d117a240c598890b15d62414352836f164e21fc07b80c50d521aac0788141959a2a5a078c5a30b12086c5d28449088e23dc0d786e30712072c7f740c5959a2a72061c01908fa028c114836f0a6a160c1d58a6a8117168c062407f8d4a04f403f808b031e0f4c06140c58bc6276c324890512063e244218b310bce0bac2c48e2b043a0042061c1dd0f12082c3f682e0811711c403fc019027a01fc5c48deb076e063c3878bdf17ba13ec27880d50e1e1a941b7873101160b8407882a112860b5203fc019003a1a9409e836f00fe063c3bc814102f6030c114847d151e228413e8a9d149225c47bb8a7914b61aac35480ef08fe031455b843905d60ba41c481998b12086a061c34107aa1de41e9818f06de0e7c3e08ff106e60bcc18e81a70186115c06a417b8ef205040c783b70d4a03c406a84ef073e195438e87fe8283050459c40f188fa281c4b8801d14922a741148a8f06de013441e80ef143e31f40f685e7120501fe078807f1e4e33bc80f801481e304f480d8019003a1a941b7823f0412089c37d878501e23a04114847d01de2a3c54e8a49143e25c47bb86ab0d5211fc39f890512062d740bd8f890b12179c088873905d6060c535417b8e7e24345dc8a7912e216240bd823b0b06365c3ec87a114b505ee2d084350e660c84194860881e3168480d81db050603c43188cf3086a1ccc00a8321033e0664194830b060e10040c2845d02f611f43cb89ae81e3195432f847d01e10a0e80d8341180e09f4679863b0caa08a423e847f151e2a7450f8a5b018a41942338b7681e303c4503423f98d2393a0c2ca791c52053a09ec11d00f22d9c1da813d00322ed4430413d86de10ac09e811d00f2061448787ad12062cc411f836f0f123db45c487631446028c0ee83b706fa0bac5148a0b07c217cc8698b2705b2097211fc13d06de13642158789031e2e220c2c741023904f600c836f0856061408e8a2f076a28b431e823f0e7e240c598890510862f043c48a31105a23dc14186dd0dc21b8c1b58357027a26dc30081c5050a335c511428592920dbc175838b01460fb443f8a28827b0dbc4a486a90d561a0c11b8f6d144604f42fd83468507047451783b5145a18f411f873f120a28c41b788f7030a242c57587bb178220b44a4905117e2072c14186a90d560a147b68a22850b242c575811d145e0ed4516863d12920dbc17580a31452162432986a68507072c4db860102aa1a3c1f682b5050a0dac40c839b05d609920c2c11d145e0ed4516863d047e1cfc48287bb1eda061211fc0790239028e3c480a3068d06ae7b6801c830b0ed45168a2306de04fc518811d145e18f44a4873f120a240c487883310861eb40c28a2307060e0442183b5145a08fc1b78a31105a28bc4a488f70bce0bac1ac821d0d2a15e436e897c830b0eec09f836906ce0f841f1828304c60bac0d58185043a15e211fca31023a28bc31e8a35047e2ad467f8c86878f17a47df904c878b17a43708b4a876b0ec41a18a3487670e5411b438d8cbe20ba1c3c225105d0b2e32482ca859f270c16787c2835b19540d6405b823e016a0eec78903b9006e2b9801a86e715cc29243718ae612da1a9c57309650d462b984b8821f15cc2e84023821e008a0a6c14d0045054e0a980228693171c0114325895e008a18dc5c300450c662588022862f12ac01140938126008a189c51b00450096012856e81e703cc0a740c5818a053a0d6c6bb03590b7e00f882684171e2410542d58ae622ca078c0f1029d0b4673d814e859b18f43934027804e114a0f7c66b03dd06261f688748233193c0c44037823200da015c02b0bf100a601485ea859300ac2e542b9a15204aa15bc73d029d0aae851826884a70d0412942a98a261ee214cc66706a109fe19f872484fb1bf445f41958696065213bc463118107ee5078268826f1df408a4133a20209a2081cfc902e503be629814e81b7369c13440bf87f2317a04cc581004501e61978dbd06520cec4f981031452320c05f809901b6289402780790cce308c16f80ee81b7040c51480bf01b5040e19d89f3058a36f206dcdbd0a6a320c04c8e95145e036c48189db145a1bfc38440db9b7a0ca4598853d01ea308a05fc535190636f410f877d017e3a5451240bf9b7a087c05f4099865e0cec4f98105065240cc19280990efa0cbc1e5879512522ebc13b832f017f0cec03c89f281330cbc19d89f3020a36f41948c2280f30ca46de827d0efa036c0999101009e19e41628c83145204dc05f80e512062d5459890cb14621af40fd8a2704fe01e424880990dee106c6c8811f020509fe2878fe883f7149c2c18539004610d4290848c817f25241548a311aae0194713892901762fbc05f8538826f0b145148c83009e19e45118795077a24a44968bef117a303c29e843501ea123c3e885031a9904ce33c804f058a04dc1a340db8aca289c06d8a37004300842c1802281b7157c5148565144e320c4a4811108c6) (q (ReplayFast.packedGroup 6 0x49408a81ff1c86034a0ffc37d07261d940a74125800e031c25f81f281a70cdc36f8d570fa604b44948927125e0efc3f587c70f761eb46e283e9024a034c11d821b0716205c19a8265092e1a52092c12504660c120f9c01b0192048c0c08337036e001c09381f3023a035c11484c903fd08a6148829317f637120ffc59302ee08b20f9c007018e049c0f981f70b06024a0f9c007018e006c091804502e61a947408115024e03240c0833704d206dc3528593029e07cc65187d283e709a41db83bd045e09ba091c12303e6164c09341f3800e031c35281f316e1048e00380c70d4a053c09181ff0cda08a40f9c1f30a31048e003814f003603240db80c702ee1a940938123023a0b8c19680d704de2dc40ed876506fa3f7418284bb178a215c2ca8dc500c5048e00d8127000e053c0228269019206dc06381770d4a0e7c0fe8005024609bc1de8ced0f3624bc1be800f0f5a0f9425d828d045b165403142299fd6185a113c15706dd01161b78007018e01140abc583024d01160ab8f6d03fd006e00380c70d4a0114093822706de006c082c587029d006e0ff836f079a14647f681d303aa1d94193837b074e041400d4227808a049c1148513044d08a60228127000e031c3528cf0844f04ac022812704d2069400380c702e6050c0ef84b5022907fe13782e3075204720efc8a7219504860ff8430808b082c02240f184b23f741ba402d868200b2022c045004209a2022c1110b26011408e8007029e096c35280f1125236dc602826e81e3053c12d812b0d4a2fbc29e8c0501ea13240a7825b0a4e031c13783bd1b6e0d04116892f0b2a1eb40a780c702ee018c3c88797051a0a4c0d1805517ce0f92022c007029e096c09580c70d4a0bbc171826f01e22244472819f04d2132435c8045024224a4497889b17de1eb429c84db0a12119429585dd05e23712090c12b0c522f8c3b681cf076e1b7400284dd0e121954740846305be0b1a022c2e705c609bc0cf8269008a096c095858305361d947ee812117de24a43b680050caa024c3cb82de82430b9c17281770a7214f407d87e1073638ac2238143022a10943854045825622ec45b8bef16aa2e74427804481e30b8c137825b02561654173814f000e05cc078838f051a0484134819f8f120d1c0ef8cd6824301ac42a8121078206c41f241218fbe03ec2618d1b1bb501ae5aa8b9d00d503c60bb84c900c7018c47540458256096c022853c800f067c090800702e603c413485f504521aac35485e302ee1a9411f822705ca0b9c12b8929124e24bc44d8bef0f761eb414182f505e2036406b802704ea0f8415382410436130c3f2881f01f62c346ed86950256126c18942838b2a00ac295425782ee11cc12b42278d4a17d41148121044e09ba12bc76f0dce18a45d4836a847f09bc1348173044e05dc17282e707820efc22a86e50b621db449387bb0b2a090410d881f0712099424b8afc81830e8c6ca8b9901820c4418a833f18ad08be201897a844f301408e422186d6218c2f18afd18ca002c1f9896b1762190442d419f800e160c003817301e209a435586a90bc605dc189812b04b6208c4948fb70b2a08bc3b6412181e209a40cf8120841b169c189419f8b4e020a090c6a502e61aa435585f5045203c400381210bc6067a085d01b202e198410f862f021a0b4c2fb90270215082e2c1831283db0d2418d8014834f08844e1419f9c1209a2090c17302420ba4175858304d20ef408a8141862605dc0958c0f0b2a111c353412185c6047413485e30b0604844948927125a24bc5f788bd0f5a020c0a083410626024c0958225094e14f20a0c269077a0b8c08e82e906aa0bac0bb80c90b2a06dc120802b0bbe20ac3b2850306fa32341f28329066e0b5c3b38181034e18ec80b862f05a61cba090cdb701070c4c12d4007824e001c126401182e6045400281212195001e2fa8229024e05cc07886ab0d521a9400881410106001a0a2c3a31285020e13485a7077e1dcc4938843125209bc0b981770b123014153811d0ff216242f180831e6208344114083810615e40a28822800f05042fa8229024e004413780f104d2169c0b986ab0d52178c0bb86a5033e12643b68929124e1f1c3dd86950b121d9460282a704820df408e87db103e099400382e503860bf41438302833f0504093801104de03c413485a70bea08a40b986ab0d521a940cf81151aae24bc3d681770b121d946028241046e0df408e882b06d60f040d8827507ca0cac16e419f8bea08a4008826f01e209a40b986ab0d521a940cf41a783022c7c1948d42833f169c0bb85890eca301411b837d06d605f41e081b10dfe1dcc0bd885e828305cc07882690dce001437286dd0bea08a4093801104de1aac354817702820f040c7c4c30331050613485a70d4a1dc449787ad180a05dc08e814102f7047419588a103010506365823706d6328c13a401181e209a40a080f104d20ef42fa822902e61a9441980110d1215dc3b2837d06d100460788269077a169c0bb81730d521aac0cf877312521eec421883306aa17d411485e30d4a1a5413082630b1200442bc8765046e0fac09f836306ba0dac0bd818f09b2003c0a183510f79067e42185a70dca1b9c3418589046e0dac09f8578831f1aa435582370bc60d941b3868904c2098c09f854106d6102421b87fa82f7) (ReplayFast.packedGroup 6 0xa5436e83b7000e001400b8d41114218ec39080f5030207fc7b481e704262292021c5130a32390c126800f00f21d044818b55052a2dec1db83ab16623da407a8d69086a36ac36e8327192a082410b808b03f22fe416180430195034e06986c7033105ae15d826a821f25d41f386cb043613ac19a82af04d502ae51b8269026620545258a91185e0dfc48281e1015503de08a83b71b0d02be117815316b5022e5188a25145228bc2db89ca80a309a408e812b04de092c17182a2802305ac54f400fa0820144007801101ee3e3408780eb07460df405783410e82240c4878b5516621eb4045824d049e2dec1f18a5d14f606a45d28b27153203d447f8ed8811702bc0088051001e0ea407b810f1f1a1d044818b3116aa1ce40ed834109760e8c126808b049f0edc1018cab14f636dc51e408b920a240c4878bc116aa1eb45bd89751522292c52e8a7b153e022c32485e31c8903de820824d00a2003c149851308c60ea425d83a306fa00440578741120a240c486890f050e210c5aa8b31117a1eb413a824f0cfe03dc5258a7b0772434c10181b719421f242ef424f96aa144c1278a9114962a7c2f187bd0406208424983610af1093e6d5824f0dba1dac32f86d304d90a861de9103159d0a5e86d8ace8527144c028800f09760e8c1be8011015e14640df824d0e820a4c33f890316622d544828843050e09d414b80f79b560ef407b84e91ad228f2149c90316622d540df828704ea0a4c14bca4b14ba29ec1dc85a310fe2c9c715843d006d0a4e1db8dab049e0ef43b58d4109a228f2143c903121e2d543d68c8b04eb27ec4fa8bdb141103de1e083bf077a0dac51e88631ed203dc24f405195a601420b8cb4d0c0d051664f86a280a341044a180111f1a05140b8824d0752004405787630eca11ec7f386a50e461b5418a831103b60cfc7f08051080a18cc8358f3f20b6023464c890304062e7c46f405180a2122c1d58e43086a18cc29c8c4120b5093e567910516f5080e2d185a714f507e65298a71174a2a220a2c7650752250c127408d95222bbc54c4011815e00441be83a30119043e07581f8811b41041378269077a144c095825b17c624a44978bef0f5a323406487390682146429e81d3094d0046569808d0e7203ac0a2834112860ea428982a5001e04ac0fc8143018e09bc82082690022093414380f5202e09d2046c0c9015e4104134829705260ea40638463208209a406481b702e605dc3b286d5113a1b4c0ae80ed062a0c4419f81810406315c00f85130256096c046826f184e11ec391810e811b36dc494892b125a2fbc3e588bd1d9e177c650808c821f2c4c1bc8d95029a0edc1b8810f15c608c2149d04104d203240578293052f0df41d1826f191a21545aa8e6704990a4e1d48765049f2274076824f07fa10b2092c33b13ed02be19480af024a00f42034287877a1c4a092c329007a049407581f9015e3e341d48145010241041428339142628342d68cd2850b0ce45104283849a0eac7218323063e03d41db853d0e2620c45488a5d121a276a0fcc4230ea504960578329001e250c188830f01da01dc0fc8406815f0ea419480af01ea049439c8943054a088c13acfe10645088e194803c824b0ca40648337007a0602057d041015d00f6289851900ce085c01e40af815e04920b8c76501da2272057c2690652093429a82230e260edc1de826f074605141bb8d9506220c3c057817118ae405c3d9800482d70bbc0998a910bc609a439f890510c20b9c5e086c712062cc43dd8bc5170a19fc28c81bf075625d414182751442271c0f386a50d52180c3b2837d1c860c144b7816b0d4d09d6177881505ce2a442f1826907560934293897504ea076c30086030d5215fc7218a9912de2e941a742758a32085c54886c7049a09a41d581d904b209d41b683af064d0a0e57b8abf154909d62f1824d0a3206fc4ba87650d4a1a4c10e815d11390996177826915da0c14639881503b601845104257844a00f2120c5a71c8d016602c8376847f1a4c34786e5093908ce18b86a082eb05d4368422f829a08a44ab8022845b067404c422986321a6a0f9c70703e5089e34d831700ed07ce192869a834b1b7434d401d803a29220cdcfdd06ed05260cd83268243195445080d5052e02fc39741058caa1bfc45080d5192e03f485f84571a79021e1a0808681a7073c33240038caa000a00dc14906ed001e00d826906de001c06383b10209018e00d822704d1006e00380d3024e048400d811d018e1a942c18e81008307dc049401b800e05cc00d80d3008206040d2820d0302018c09341a5824e096c031c4c9034a20d42ca81770b2626ec03141a596aa2084340876c825b2ce464985511a8101063528007018e034c090839f023a196c09387090dfe1524307821f155a0fe4020834d064e03241db8d3b1bea09ba091c25b1c4d04860b9801b022a17a441189290062020c6ab40f18842183a069c00702e6034c08a80c70d4a069467881430a26077c09540d3800e12fc0634045897603c4743401b800e031c00d84c901a607cc064812303020cdc022817302ee1a941d4814f02a21abc3ac8599043604b408a80e91d02263c32a8120825b09a40db87d3025a0efc19a82f9024b144c09540d383e6048c0c0804504d2006c06481b70e6e05cc0bb86a5023a091c17282e70992))) (q (ReplayFast.packedGroup 6 0x23145a989051216240c5e087bb15d62d5484c85d51f6a33b4058c4a10112088440c8863101a3d1433e81c8811f16b44ac800114be29c42d985b1011e01e46418741120a240c5e287bb16aa16540588ced0ede440c1db83bf06ae0cd4022821b02fe1aac028840d01ed02c603c8741121e1eb44818b55120a2f042d689590b6616c436e86e70ed60dac099864b1142341a047c0010b5a297c538808f220604ec6768929175e276c3a080b10a0204fe1948136827716b436e813b11423d3209dc5b3098620942d886e706d60ef42d689590e822414481890f17822d543d681330c92192c2808d07013e06dc4fd834b026f087c1c6408f8b5a29c409b8741011e240c5aa876f076e2e640a6881a826f2e447a6408f8b6216cc373836b0ed616b44ac800114be1d044828903121e2f045aa87ad026618ec325808f1a0d04ce23986ab0512180208fc6c30d3a1a6c48890d51cf101ae2d686ab00d6086a07bcbc116ba218487e860481e311bc12282bf02d5022e1ab836b10862f145e08f2d0c7a05fc11a82150116014206ec33917e5032e363821a81831d04072813681630ae453840ad8cb2068204fc3e71a020f8a008c6c9002201d482e409783960842046cb4319d902160bc8cec80a700041db800e806b365480d8c5708060c3a017cbc116ba218487e8b1080231b24113400f8f860302000c001076200044c5802f04d2003c08e8001006a1b0c71a801104de0b8c1bf83bd049a399c493883306ca0964350869d16a21c6c078860f08520d4a008c513005e09a401a824d0b4e000400881150d86050c007812b08822e941188bef076e24a46d58765052a023201ac02f04d200440a1802f022a144c0b9812b04b6077a017c02f159a1b340004031a0aa0c9a017c0010d9a33c4018802f00020044007824d006a29745258e5b102a2a643368cd9120a2f1462a81db113223dc54f4035801e01e45a08b551662399c5218035147100c600086cd19e209340178011001e01e400085130d9a080c3a0890316aa2cc40188053010a1b343b88dab0eca0a541db808d8dba0e947ee83a712b635e433682c680a700c43a0890316aa080c2828a9880631d044818b3116aa080c02984330062021652e8ba514f5014e3a0890316622d544828bc504062a644b28a9314aa29cc3148dab0dca16142c48e2b039e26fc1ab838f00a20bf40ed8fec80a30b94042402f8002003c366801100f209340178cf1144900be51786430e8a240c5988034802312fc000c00f00020dbc09e801100a205dc063826f05c6014c08a85e100320d1c051800702e616840958acd10c2208c3fe889d114a21144708ae102ba14e42da808d005e1b8c30e836b11921b1c2628236811b04fc87840538002014402980190495014e000800f027a0144008826f018e1e2400c8b6f0df6338400385130ba607742788181013e366c0a14051800200640078001027a0144008807906de149c051805280a3014400780790022000400c813d20d61d044828bc5166e02346f7813c811b41ac521863d0e7e24144308a450c7a1cfc4828bc10d8e243c3d689031662242c575884306de0b94173878901460d1c3b18a3d0b420df443f8b270b120f1c10e8e1d03810146007807900021d044818b310a320eac1b7887f164e10d407a902b00a1014e3a08905178a2cdc48787ad121a22f44818b3114e2290454585a30b120b8c62a837f21ba393417f81c71d860e243ea80dd036e189c0584051844a264a008cf6d0003003c0468001146e09a4099881514962a440298905178a31540f0824c800302340088463001e0934289851900020474063826f00a204ac1de82e3048e3b5c2f081150cce086478c40019c86146403c83ab00021d04123890316aa2cc43b8853d076e085c260408d8022118c007852706aa093428985191c8606fc04b8a3704d225d40998a9114f630bc4828903121a243c5e28b31117a1eb443f808d153e07ec35e8765023e0df436e86f316b609941358a9902fa3b0c7df8474812f390c28c824d012e0a5413c89270d7a210c6ba8b510926128c2bc813b20ed025e007801108c60d547218001018e04740bb824d0a3206fc293800702e6092c04b8115000a355c7138929124e0b9c46387bb198a1a3c346818104b2126c10b81d90712076c43483ee812f00441268519003e089413e865f06a218cc3de8fdd08f500061268519037e01e41d58741120a240c4218b5516622e740e787710eda213c6b4853d06d60d5c0458001073621dc05d844d0c3e2182046c2690a7a21fc4218bc1152225d42f18f2d10c20b9c04b8a990c7a16d422386c707360e244498869012202b428486a90119025e54889750c3215fc4bf80db0af21b1c2c28589030e025a055cd691ed210d407a80fb06620c840888196811700241f984ce808702244784011801e093400880ab0a26010c0a1812b04de0ef41238d87022a19841544043849a146403c83ab0e82240c5aa8b311b562dec6b486dd223610d42208c95221500462898e430a32003c0218a3704d22a4452e8a7b185e19244818011166209e435e8c3f1679010e28c8513001e010c0a1811d0256022c194832b03020eb45cb80f68117010c06385130256003c08e81430a32390c1268c27011624a45f78d69187e10d408a80170e363252045c5130256093428c8dab182a) (q (ReplayFast.packedGroup 6 0x92c0b9800100c60c4c30c8269018e0004093812b0056047403588a5124e213c6ed85390eda1dc40e784350dba1b941db82ed02f60cc40bc87e50302044407d860d016608e2035c59502ee2f045e288611e5a03dc2c882e7081a104c094800d0c02236c328832b0a5218d2015c12b04d2031c0008127005624a44638bef1bb614e407a8435202e060406681430cbe324c0494035801e020a015cdb70ee209bc1db8034801f003c548802b05562314035402b8002003c5368583005501ae2bf8a9880b31aac313860080572414000800f14da2a4454f859500b228dc0358a990c7a2f043638b5d0bc63cb4015406b801e016451b8001153e29b4482859517822a442f18f2d10c20b9c2bf80db011e288202cc059001e2a4454f85e300d602764818b31120a00045368a9106520a1419d8a090afe094c54c863d062629ec3b38539080a117c21a8679009e19ea035c00f00b22a7c05b8313120a2f040008a6d15222a6431e8c7b05de16545ae89030bc625d453d88611e1602ec0358a4b01a6179c0d880f901fa060a035ca99000229b471484471e1602ec4818b310b9224145e08a910c7a31ec1778595121e1eb44858aeb171e25d43ab8355017a28240358a210cfa04fc04e40bd81f202f205bc0590002003c05b857f01b502de1898905178229b454f8a9118f60bbc2ca890f0f5a2d7448185e312ea29ec4308f0b1c5202ec05b8a4b05d215fc51080ab0436060c03780f90e2a110c19a40b79522178c05b402b90c20b9c015852b05ee419202cc00f153e016418980f081fb243c3d6890517821aac3138b0e81e324145e0800114da2a4454c863d18f6243c3d68903166225d453d85af0b92034c05e8079190603c436385db021d02f6525800114da240c5988a990b921d5c17780bd050a0cec0358a0881a7178c31e890316621724482886112162bac3dd8bc105d60ba406082bd042a0dac33e84728183111c23a838b04c21b8c4468c64817b24145e08a91153218f463d890f0f5a240c598890b15d625d4078816f1f0613f410d83c7066902de5368a91006a15ec1e583c914ba1bfc32f80fc8157178c355816a80b3003c54f80010afe0a14189857f1442036c4828bc114da2a442f18a7b10c2016464185951e5a0b9c047c6c703ce00ac83240598b5616bc4828bc114da2a442bf80db18f628845ae85e312ea0bbc0478a5d0cbe01645048341030d016648787ad121629b4548897500b2292c3e5871508a90166177890f0f5a1d5c1aa8035076e3e0c02c408f8826329416590eb038a07942ec80b70232060a035c34b1f5101660db87870be5003e007800101560164000808f001e160c184806b142232444ed89f9149a0d1409b4059801e000402c80ab8b06298a02cc00f011e000402c858314cd01662c1890316aa16f40e7876d0dca0bb43f28d570bc636dc3b883b70dba2cc44828bc1000225545328a3b006a289c02c80ab036e27e41628ead0102161406940ab92062d540e7866511221db4372890d117a24145e085df1d9e142432480d280b3289c52f8fc30155003e02c906b011e0004035800f19221d0439e80c1065e18ec79f82771a7e02f431e8961151604ec4ff8d5714e2094c494806509761b4c44d8bef1046301429c80bb0b2a290422382e905920e24242852a817b2804029c04f04fe024a007c059011e240c5aa800f1516355c544400f82fa14d44818b55011e0164000906b00d62b3c0078a93219e18f44b485951b6e242c575890f120a1dc431486e900a60bb41ab836b14621fe43f281011e5a051c07f8455017a07a41c5840d1ee105f64818b55011e0164000906b00d62b3c0078a93219e243445e8b31120a29d47a785c9187e1644065413f89fa0582065c62910c2137405d85df036e0972007c90d117a16544818b55120a2f046ab87710eda073c3148965076e1b9426182ed06d61f9409f8535001e28bc06581011e7e3aa4500413f96aa1db43728d5712ca18a40e7859516622f04539813f226501ae5338a6308c2299202cc189011e01640358a8b0002240c5aa8db70ee21db40e7862914820edc36e86e5006a0c4c516807905da1f941b58903166224145e2896114e205f461c8ddb022210d412e83310376285c0f1845480d701ac0c4c7410e7a0ca431d8187870e024a035c0590626023c481861900d629d45aa876d039e18a45ce804280d724145ae8b950b2a240c5aa8db716622f0400087710eda073c31483b70dba1b9426182ed06d61f94035807902fa178c08881871452032c32588a11425061e6ed8f3b017603ea0bec90516ba2e544818b3102f228a408089fa82f3376c29c80f5086a0c84198819680d7178c5ca901b006a283451e864b0b2201ac10d816b83ca1802080c90d177224145e28100827f21842c880bb00d6097462481b7012313742ef4059811e000453383130002298c02c89db06121d04526813f142101660008a5f14c62414481890d17822d5459888bd1b6e1db47db8be314761b9426183b7112222c401a80910eae192432582b3142212ec10f8fdd00b1024651384c30dca1b742f189550c321b1c0488539086a0cc45088967082a419402f8465031100d61d18034811f169c047413b99221cf44ff82c51e7d04ce0b78472811f0c4c04740cb98f6032a047c5b30b6216b453a8a711d42023c83786df0c7a) (ReplayFast.packedGroup 6 0x2f045e2801100f2205451b817f1d1a0dfc17f80d10ac216442e24011809e0004002803114960114031802b076e014c00886dd0df209ac0f6909280231af400840538d7a004402986dd041209aa031c04f152200140188a4b008a2a642f081fb0e7a0a1419d809d14121684060825280572a440fd873d121e1eb44828bc1153200c4525802b02de2a444ba86bd0cfe1d5c82e84bb062e171478a84051ae6117a029c6bd20ba01cc0088317045a2d6a027c0050062000402783bd21060efc1e0894d1476014c03c8a2300ea290c007c5e10c7a1d044818b5512162bac4828bc10dd2003c1ab845500a207a4554405380620ef451d86bd00ca290c31e85e1118a24144818b3100a60ca419c833b141a27d41298313062e440c66187670a1e09c2029c3bd00620194521805300c501ce35e905d00220c5c5ad81490131018e31e86bd00e6391a029c3132205013e002803100c6013c029807901ca240c4878b550f5a02141238db71f0a2b045d4822b066a20942ed809e810b02140724053809e18640318005011e0ce419d80bd0166285c4ff825301821684833863b00a634fa059c0050d7a02cc46240bd80621af45208a0d13ea23141298903062e03045aa85a1034a1dca047c0310d7a1d044818b55011e0216520890f0f5a05bc4a6890316aa2ea43148fb508a9013e03180050062013c03c8741120a240c5e2883316aa01d45178a4306fe02146db407580621bcc02283130126440c01c84351929013e00280310d7a019452180bd06720cec50c8a0104a601d418b80c10b42419c31d8d3f009e09fc6cc40c1862e1af4008809916b6067433140bd8e8202ce4818b55011f33b4039c6dd0021019635e86f300234174039801080c70014018800114c628ec0228a650c7a019483340458d7a1bcc47f869b048e010618b905c80631af40578031062e35d404940319fba2b2c049402b836a0e0c1f1400f8bc218f47c44005805600040938583005605cc134800100c6049c0bb800f0bea00c413783bd000a0474171837f008204542ea8929124e1f1c74b883306ca16542c8826306b5010613483130256091c6268c0e800b09a413783bd02e6010408a80050bd2175449489270f761a3c131825f008204541de812710460bac2c881408083010470f4031805605cc134800100c6049c0bb800f019a04740188115000a0c4c2f4812b04b6048c8658929124e0be45f787bb0a721a342238051111a164424e4031862600c2015c02b00020124022802b001e0004025c5831476169c1de8e6720ce24a431d8baf0e82324438640458056000402280498b0629b2022c02b0b0600ac00780010b4e01144a88a651aaa1db43228643125228445268baf03de01e43a040458056169c00786cd000219546718c0500f21d044818b5516f61db41db86dd192e0482015c00f00562a7c022891d00920c4c4a54049948a24a40b28baf14621d043c8833914350116189802b0002299c54f8969001e1b3453a80310b5a2a4c602807914621d0471489051206243c2248447178a2d5459887ad219e036c0478357143601444dd845480570c4c01580450bd2003c0258a9920de290c88580d320ce24a40b2863b175e28bc3a080490379012e3668e1f0082076c03c8741120a240c5e28b550eca0df479c8a371906444a015c313008a17a40078031153201142f4800f0062259453985ef0be21cdc015906f019a01e451787411e1624144818bc516aa2e747db81cf006e115412e838f1e6d00c636680311c3d011618980450056003c53d80b3153202f452580c10f22012a060c9750d9a0a1451087411e761914482890b1206243c17582e90f762bac59887ad209e030406d84751c5103062d785ab018214fc12e845507020c3205ec045005602cc54c8a7b12ea003c36680bd00f228dc3a089051216240c4878bc515d62cc43d685c901ae38a4223808f1442191482780db06d60d5c02889bb08e5036e651816081af1d044818b310b9224144858aeb06aa25d42d7808f1442191482782451e760b9417381c108aa3e541c785f304b902ce00786cd1c3e00c4020804b902a01e479d4045862600ac00780b301b601e43a0890316aa034c3a0890516ba2e544818b3116aa01140e78d570eda18a45399133145e1b9479d8e29017609741b582e501ae1162022c741120a2d745ca890f0f5a240c5aa890b15d62e3c3dd8bc5190641bc04786df0baa3ed41db8191008a16b450985b10b2a19141b58357046e25ac74587b50095036e00780b3019a034c4948baf0e7a1d0431d8329190a024a069c2a1052d033600780bd8d9a3012059c6cd1c3e01040ed80790e8224144818bc516aa00c4059876d1b6e00e405bc6dd0f4502ce6418c55220500c66718655012608940fa81d5192618cc0828d3b0061023e366806b8cda1524049404b871e26ec0f182db05ce090c489843f009500ae0008a6d001e00ac4a88a6500d601e43a0890316aa432c6e9406b80ca1db44948baf1922037466c89f91422065452640658b5a374a015c00114da387c32a804100f21d044818b310626024c52f8c930b5a33d2007c00f0002049c2c1802a806b00040ab402b801e09a40158005022a092c0b9800100c6049c18981770256096c091806521960be405d8929124e2fbc3dd85910a722d5c3468447039a0422015c035001e)))) (q (q (ReplayFast.packedGroup 6 0x43d240cd80022e6a063c00104cd0306000878c817b000483e40b380023dda057c001222d028e0009072813f0004852409d80020ada04dc00122550266000910c811f0004762408b800203ba034c00100d1021600089708107000454e407b8002054203ac001029d01ce0008a0680e30004535406b80022a5a032c0011549018e0008a5a80bf000453c405d80022a3a02dc001143d010e0008a48805f1acc156400f8002003c54780218b0e00ba007c0010042003c1b78071001e00642f0863d027a0dbc39f85870039003e0008021001e2a5c5178a990086000454b80518b0e0c4a007c0010042003c31e873f120a2f045ec8b61000218f439f890316aa242c5758905170a2f042f08051146a00dc31480538b32062a028c05300b618f439f890316aa242c57586990bc21ba43148335104a0dac4328357121e1eb44828bc51782017402f8391036a2c7c0f38cc51da60bf435b805107da25aa02dc63d0e7e240c5aa890b15d61a642f086e90c520dac3eb890f0f5a24145e28bc10a4e016c1c781e91e66314410982e7106e371202dc63d0e7e240c5aa890b15d61a642f086e90c520dac4828bc1121208da029c0530c7a1cfc4828bc50072079c5d940538c7a1cfc4828b850bc22f0401b890316aa242c5758baf03160f043164043a0de29cc3a0890512062e145aa85990b2e0e640e78b3116aa213c86240398c7a1cfc4818b5512162bac34c89051a0617845e08b85006e243c3d680391f9e0f0468a829f013d00e631e85e10dd21a640c58089072e059a01bc6b30eb60a3c300401d80020072010c0370686008201bc001004204f400c8f770e82007648190dd003900d61df8db880430084017c24d001d0086010857f0042003c3a0890307562cc45aa85b70e96305436e83b7043e0cc466d8326804300840008587151d00860108025800213ca010c025005e427c01040278b7a009a010c001005e009430c800f0a4e25c40778a1f09060b4439f81710e6e178c482890306662f045e2821302d213140bf823b10da351401083aa805f161c000802501de120c39f809b120a242c481890f178a2e3c5aa87ad099200d45d9802e806b000450f80ef0d4a0a043558f491d6a081c54e83b70412111437986391b3a075a017c0010b7a25c42e2821b004f130c6218664804b003c1268001085500865988b55182a1d2c4278fa5057e010a007c001016a01e40008021144e29ac531800f149a276c482816314762e145d78955006a00645368abf0b0e18b435283b7015e41dc049402180f200048a2800f00a6164c0008741120a2f1452d829d0c923cb41658591005e1cdc2f2817f004d003e03c8001001e29ac5318a2712aa1d0401a890512062ebc00c8b8516aa29b41cc85970b3208dc2c386290c5a0efc01c854506d63044532400f800245140108053004a164c000874112062d544b88aa5152e3ed4314800e804b164c30c805308c6016c01289a7006d016e32f8741121a22f4482890308c61cdc2c881a100022a945988b5520e629e403481cf173a032a01bc001154a1d044818b3116aa24148398a7900d206140e78f2d10c22e7442783f5006e1832012c0010e8224145e290fb12162e3c0778a1f09063cb419982fd10c232ec0dd80d90bca164429b80250516009a029c001208d013e00082728097053449e80ae80931d044818b3116aa213c10040458de600e45728d96808307cc114845d192a024a01cc65f1e3208940494035800229ac1c98248806316c43728e4680573cfc8358ab6802b0b3c26989c2801b290451d8c49147100162668352800300041d88004800300141b78035002a00ac00086b5001a01e43a08903000a04f400c80a3033e437451d402b800a0dbc2c1800114c6000400680790e82240c002813d0f12006437d8cd714ce3eac51d401580420012008c33f0d2d00368208005800200340ab800d00020124000801100f21d044818b55001a001435e80150b4e2dec3b683b70dba00ac025805b033500ae3cb8d790cda047a00ac0790b0a16243a0890316aa399c2c18a3b14c6289c4aa85bd0b4e1db40e78b7b121e1eb44858aeb120a2f1400a8a650d6a18f478d807b1f121f5c11b82e718a20e3c04582db124500561db8741121a22f44818b5512162e3c33f861911fe15f40218a1112ce13645ce8bc70c96005452f83dd021a3e4c11e4011801a00040ab800d000201240158339001a001400085830d7a004450884df11fe298c4628a648057003400286bd00021d042c1801192062d547338c0514750036002800d0062004401c8247005609ba01cc6bd00d500ae0008005001a00c4008807906261d0448787ad12062cc45aa8905178a1af45258a23220628f403a80db1486433c51d85951486253451e8039198616442e484470cd60dac1ab8051113208dc0ed8f7880231af460f83c3008226aa006c0050022031c006811d008a00c413782e304d20ef401581150ee217846ee40458022020a015c031008a09ba006c011000a00c413780c704d2019408a85e1010600ac25d8313077a1dc449688bd125204540bb812b1046303c6c382f905d60ba4223800d112a142414d85df036e1dc44948bef022a05dc0958823181e14f417582e901c500ae00286bd20b9004600280310cfe00043ab804f12ea29b45488a4b03f6011439e8a99120a) (q (ReplayFast.packedGroup 6 0xde32f86f311fe325c396899f05c100b600a865f0341003e00a865f08c603a42898741120a240c4868b8516aa2ee445e802b001e2504016847d0eb62c240b68f8f1496440c520825116f2165c0e786e5035d00b632f8b7e8057001c074813501d60d041c38972801f00542898741121a2ee44a0890316622d544828b8501d228244fa89ff13f6003c42585970b32011441c821b0986280a00ec007084e03ac3a94015804200dc00e80190106010c035808506de00ec02d8645002a01cc060809d1216240c486890f171e2bac5988bb9117a1eb4827802b00c6011c1e28ba504aa160c1dd85850b121eaa015c0c100e6118c04d851300be168c2dc8ca10602035a00ac0370076016c035801d06de00540158063112e240c5988ba5005a017a015c0150cd6001c00a803b006e00741b78341005a321402f8d830b462bea00ac03b006e00741b7802b002a034a015c00720b6240c598805d00b601ac00c836f00be03142d18b270b122bbc166802b12de131405d806c807700ec026c66d00dd00ee003803700fa0304039822b003a0064041804300d60dbc02e804d0e8218f4482890b121e03f45e087bb15d61eb4061833f161e05540ed830f06fa00ec1e38193163d01f60038037003a0dbc03e8511013501f601b806b003a0dbc03e80d91f1a034a03ec007026a026a037c487000d014e8248006805b00b4003403786860076029803700ca010c035801d000e1e7c02d80dd01c2240a029c03700860074032806b00a6001c26f809f0119014e02d80dd00a3240c5aa8db70626028a01fc2db0522090a01bc587006d00ee1dd8f66806f00dc05e807b006e007401d8313000e1d044828903170a2d540ad8b790d4a1b7436f894b09be1a7434d82c1209619ac6574037803a00dc54c800714960e144ba879f1442191406e89051216240c4878599170a2bac59887ad1f1e3e3453d90d3007e2a7c82780e306d611242d58be8807f1a942cc859712ea17d433f803f19e2028452e85db187d00de01b803b9486442c1024037803a01ec7c6874112062d545bc86dd0dbe00ec4a5402f8dbe0902012ca5f12a220e200ec025003a01ac021806500ba18f439f890316aa028c6db401d804a007454c897514f6292c54885e10c7a0e1439f89051216240c5e08b8515d62cc44848f8f190e00dc1588a6d0bce1674597802f043623b403e806e803b007454487412106258452089051206243c0298b8516aa1eb47c785d51e92132401f401d803a2594521910b070a1d047d38d7f1206243c029802f16aa1eb425483e0803b18f439f890316aa17844858aeb120a2f045c2803717b200740284053877a3452028c63d0e7e240c5aa85e112162bac4828bc1170a00dc5ec8025147a3edc02940258a260094042806b0086019402e80710c7a1cf4481890f16aa1eb45608f85129e0dac0478132804b144c0128f3f20b624145e08bd918b6423c05e8905170a056c027c6b312062d544858aeb003a0262012c51304561d044828c5b211e18f48478c5b17822f6401c80bc802b001c00a873880430bbc003400f8b823962003c00f004218640278025023a05ec195832d0dba1bcc37d86ff030202a4064800704d22dcc1e58c9d04dd0086010836f001e161c027402180a20094095811504d2047403a800f00420cac0c080db00010086012802080f3028c02f806b1d2a018a028c051004b01e4007401d8b323e140c5400f804a0dbc007858700e9003e012836f001e007437d80d5086a03cc3a0890316620d0c43f805e81e700941b780f70b0603ca00ec025027a006407b806b0e82020c2f4801c81ef0d0c01240f38a2601c205bc05f0e9602dc6b440b5811e305402f40578bd2241448187bb16aa1a342ba8d56804b009403a8587004a0934000402580ae0094069409b8b0601c2012c057004a003c05a80e9131e015c03d86550b4e1d044818b550eda1b743848c971022035202bc24d017a02d4007865501e602d41268741013601ec007865521fe24145c28abf0d4a03dc2c990e312aa015a07bc6f30581026e12680bd049a003c05a8655013603ce18980f281370c4c87f800f11fe1d044818b3116aa24145c2809a81eb163410d40f39bda017a04dc59321c6026c4aa88390b5a2f8c36e812f01aa06346af40f19f6a03be18980ca816b02d400080b5017a003c05a85f501de164c0358741120a240c5aa8b31121a22f47da820b0197253c02f80a300d214e461f876d0b22187c06540ef8e82243c3d6890316aa24145e28b85144e01c44aa8a65157e16644a7839300ae3ed43148597066a00fc3ea80a1052206dc61040b5801e03bc03a811d04d20454078824704de01ec289812b016a01d401d86f7041e161c02590770a3103c608a826900ea144c09580db81b602d60b98007016a432a077c0f101de091c00780f30a261d044828903170a2d5407a80e501fe03dc07d8b3114ae449c53a40f7884e19ac07b40ff92ca28bc02b8a9281ef03dc07dd0cb1452256402b40f794622afc352860e81eb1464721829481e70ac402140ef81de03c6158806481df3e343a0890316aa003c15880db01cb01ac0518d570105038e0f58597046d036e33686bb0a92146205acc1b157d003e0078021804201d2028c05100e9000600080b481b3000407940d780020742026c0010099034e00082d481a3) (ReplayFast.packedGroup 6 0x27614682911831026e2c5831281333454343400f801a003c048c0190355001e7ea8006811f2e4c00340879a9e001a01ec03d000d02067dd800680ff07bc00340218042037a03ec933000d01ee63c8006805300840144079a142001a034d01b000d019e682800680ab3e1c003405180421f32027c0ed000d01061d0800680730c1c003403783ee001a00ec1fd000d004619f8006801f001c028800d001e013c01b805b00220074035865500760104034401d8c8a026c00e851300c6017c3a28c4117490046006800f009e004403380390caa00ec03d4039801a003c0288011007101460038055001a003c04386cf00a202f2034c07b0d9e021a02ac587000e0104006800f009e015432a871d00f6019e00386bb0da20e840a680e71f763d0a030ca73109e2d545398a6515262e741f84055800e0c4c006800f009e021c36780511cee0ce400b859300490146003840b1285013e003834b00a50136508864514c90106007800d0023001c3cb8086801f003c008805b00ba00dc78f8903009a0104069806516aa18a4038806316620444189805f014601a41658b9d039e1432020c011009a01c402e800f006e016c78f890d117a240c5988b55120a0194006804100d6026c078404d8022003c00380eb00ba00dc02d8f1f12062d5403283410e7225cc0e989c300be33f45f14041809e001a008c587000e003c026808100221cf44828bc1170a0d040204011801e0134040800701d600341a0894312e60df4008847d0f5d01362c3804c809f197c027404d801e001c006804d0c763cfc027c0a70796198a026c0070682093439e890517822e14020c02b21c63f94847402b801a005e0088092801f001c00b806500ba003c1a5802b00c6192405283b71a861f0c03c402b802e00ac02e40178b0e003e007805d0056005c01cc31300f100ae003813500e2019400b82c500d6028c31e88c520ce2414481890d077e2d5459888bd0195005e003834b00a10046003804b0021003e003800f0696013c01c8017005500e6003834b0c7634fc6a1821f163900ae003873d120a423c1ce80ae802f0034049800703e20182008c2791596341435f8232801f001c09a846304560b14016859312aa29b4531802b14be299439e85ad00722414481890d20ce340c5aa88bd07b60f041df8090801b003402a8407009a003c02a800d067601ca007c00f003211f400680550082040c2f18329002e04943248010802f001c0068055001e006408185e3080e0ca414c80170c7a004202ac00d00aa003c1a1803680ab003c1b780d3009f019c003402b94ca18f45314011800e1ebc7f18c98801f001c007800d0652013c5cb840700fa195401d801100aa01ec368817501ce04e43e081a28023195401b84070056004203ec007001a0ca40078b97006e101c00880eb12e608941c6828280a3198410f8b7c809f001c007800d009e069c203404f8216001a021c05b067a01ca020c33b13fd005e19d8a00801f00340078017006f0ce402d4017801a003c1588011867239da007c007001a003c0358065011e0cec039801100be028c6079067019a18f40ca805c8023003c006833b058a01ca007c587001a0ca400783130022014c00acc5b0c7a423a008c0070e7a240c5aa8c5b1cfe2de400886df211e137c4a540118e7a24145c2815b16ba2fac027400f800e088c006c00d006e01040078015002e001c031836f0022016c44b890316620342020c00f001a00dc02f80150e82240c598836f0df612246cb4037802a02e40074017801a010c00a800f0042001c02e801700c6192439f8903120a2f0448787ad0172017c2f38b310f7601fc3b480850c32006404180b3136e312455b86010822102403882eb03b60e6c1c5873911da01cc01b828904760e0c0d983e2806f0d7c34782bf130e1bc200bc00700ba0a6402d8f1f120a240c59880b90042001c1b7805f17820a64045805b00fe017400c8083016626dc430860105d6168c2c484c5020d003e0068065002a003c32a8041006e001c0068063002a004402d80170c9e31e43a18b3912062d5405a4041802a003c0068065011e00dc70180ad00bd003e006804300ba003c03186490e7e240c5aa80651b6e0834051400f801a00dc007809a806f0034032804300a21d02007c00d00ca023c00a8065005a144c04580a320cd00361a18007002a003c006804100fa195463c8b39006d0106003800d001e01f4020801480f701ec6188430811b0044003407d800e003400a86550076263c03b80ed00fa30ec003875b06fa3eec28c407d800e005400686a508a23a02022ca210c9e2972020c65518f2024a006c3430082003c0228b6708fa2f045c2875b16120e1452085e300190116020847d001e0114126804108fa1cfc48289030b1e2f045c28b55012a1d6c5848f8f1496009c1ca80f4808b1354022406da11e192428540459472192452040418b0e003c02280810e7e24145e08b5d170a093402086a5127a1d6c003837d02ba02041c28a39147629040068a0d18c6166c7dc8e9f0bca21744fa4041802a1bcc189800f0081011647f8014806f1d044818b55006d00ee38e8006806f162c5368a3b17b6297a016c007043e0cfc1c6400f8686001c03d80150cbe003c0168741120a240c5c28b5502b61a9401b81590022338c38e88711cfe11dc5bc86dd01a9))) (q (q (ReplayFast.packedGroup 5 0x3c50480f90b5e3c2a009c73f120a2d745ca852712062cc45aa8b850026018439f890316aa00d42ce890b15d617a42ea86e9078200c2009c73f120a16740078b5d172a149c48787ad12062cc45aa890b171e002c2fa8a03152629d47da85bf0b36213c0248335072a028443487af1e920edc00e8a1b013a00fc08d811700263e542238418803b003c00e801100aa0c82015c0070b1600aa018c33506d61ab46bf859b0765009604d8007814a001c018802514d900c6018800d0016007c00380a5001e25d454c8a0914422a7c53d873f12162bac58b904f121e1eb40068355036e165c0508039088216645b48686807300e42d78245013100e648688bd0b3206ba018c007014a1cfc48787ad12062d540258039152600c401a85970c5206dc2cc80a1137d00e639f890316aa012c007890d1772250448787ad117a00e2025c00f1402280c86589fa80733ed44a781b70c5209ea00fc01d0cda023c3a386d1009e01e2003c0a50e7e144c5328a6d12aa254453383130b1e240c5aa890b15d63ed43398056800b1aec0068313167206e400f8007000a35d2005c00d0122002c032803900e2003c0398c9112062d540258083006a01744828bc10166243c3d6833b010a0304314803100b21152025c00d0cfe002c01c8071001e01cc648890f0f5a240c5aa833b00ca03042c18629009601a40358095076e0ddc0338041062e052a04ac76f1856150a034c00b00ca00e4038800f00e6324448688bd12062d542c18b3112162bac482805d0d3203ba01cc00d007206ac005803901060934032800f00e60cec39f89051782017404a890316aa01a402d80ab0016003c039833b0e7e240c5aa85bd121a22f404280c11aaa169c767818e80d301945bd83b700d1025601c800d012a06ac007800b00e60cec032809f04810256005806b007202cc041805d001e01cc006835506de019404f833b0e7e391c82889051216240c5e087bb15d62d5434c80c70dd217540c880b0807300a4126800b0032019402e800f00e601ac2f0833b0e7e242c481890d15d62d5445e86990dd2044c448801900d60934032800f0b4e035c231851301b1002e051800a80530034289800f0a3209e41128257028a111401c8b128017029423e82b10e7a1ebc482890317822d5404a816d001616342c5839514da299c013821a8017029423e82b10f5e1cf4482816d178202544818b550f7602bc05e908f0016178c4db80ab1212086c444831321de3edc2618b9d097a1a32005c16d08fa025405780bd211e3b6c2f1828f1212086c01488890016070c11f40a58b0e00aa011c1530cbe3c942838131089e008a051c0910019) (ReplayFast.packedGroup 4 0x52004c00500ba18f40354007800a3cfc008803c800b001400681ab00320016002800f000e005c005808d00861d0c001c90316aa2cc4032800d003a02dc32a8003079604b2002c00700d60194005801700e2003c0398c9112062d547da890b15d624140068355000a020c04f85e90fde25ac2ea86e90782022417d8357101a21ec010874b11ee072c02880970012033c05d900f0895008600380650016005c00780731922240c5aa800506260392002c06b00ca003c0398c9112062d547da890d117a2cc4482800500e2032c0324017800e005c0148083001e002c04680430e8a240c5aa824d00ca00d433287d5121a2ee4074806300e6016c02385270caa263c01d807702ba03040104017802e003c0038073067601ac0128083000e00bc0324025802e001c005806b00ca003c03986bb000a33c402f80cd18fa16dc6f04017801a001c032800f00e6005c2898c7d12062d540724007800e002c194800f00a6101a011c0230b16299a003c587000d008e01380f50d5a00ca003c007049a002c006801d8caa024c01b822500f6324c40580230c66010469d83768027023432a86f3035a057c05f8630800f00ac00380250e7e24145ae8b95121e1eb44858aeb0016004c54c8a9f14f6167458b8039003a00c201cd04f078e28841be8086803b)) (q (ReplayFast.packedGroup 3 0x4158807500070034048800f001201cc19d8007001600140018740800b00240038005001a03a400f80630c9e016a005c00700120014045805d0c9200b40314009800a0044003800900160034009801d03560054022800f0016101c3a0890d177225044818b55120a2e14004858f004500560088007001a001431d803b0f2e029c03380770796006a004c00d000e0044002898f00ce18ec00480810a3100460058005056239dc325908e8017002c158800500da00b4003c007000a0034008806b0c8a190c02d807f00c5004600882b1000a164c0264011800e002e002863b00dd002602786d100f9001e0048005000e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441140 : (runProg 6 (evenMask 217) (s2441140,get4 s2441140 0) p2441140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h56 h58 h59 h61 h64 h91 h105 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2441140 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z4026,Z892,Z892⟩,(R u105 (R u65 Z1681 65) 105),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z294 7),Z3654,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1057,Z4135,Z1057,Z1057⟩,Z1837,Z2701⟩,⟨⟨(R Z500 u27 27),Z3854,(R Z500 u27 27),(R Z500 u27 27)⟩,(R Z1293 u58 58),Z2005,(R u120 Z2840 120)⟩,⟨⟨(R u7 Z691 7),Z3943,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1483 32),(R (R Z2326 u110 110) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3531,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z935 91),Z4047,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1727,Z2613⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3715,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z4165,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1876 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z551 u44 44),Z3879,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u121 (R u105 Z2107 105) 121),(R u120 Z2896 120)⟩,⟨⟨(R u71 Z729 71),Z3965,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2382,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4083,Z976,Z976⟩,Z1754,Z2651⟩,⟨⟨(R u65 Z399 65),Z3773,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u6 Z1915 6),(R u120 Z2783 120)⟩,⟨⟨Z599,Z3903,Z599,Z599⟩,(R u91 Z1404 91),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3983,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1544 32),Z2401,Z3378⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3620,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z4114,Z1019,Z1019⟩,Z1798,(R u120 Z2680 120)⟩,⟨⟨Z448,Z3805,Z448,Z448⟩,(R Z1210 u96 96),(R u7 Z1971 7),Z2818⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1440,Z2259,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z854,Z4005,Z854,Z854⟩,(R (R u32 Z1609 32) u64 64),(R u57 Z2490 57),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z898,Z4031,Z898,Z898⟩,Z1696,Z2579⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4147,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1847,Z2710⟩,⟨⟨(R u91 Z512 91),Z3861,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1307,(R Z2034 u56 56),Z2845⟩,⟨⟨(R u7 Z700 7),Z3947,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R u48 (R u46 Z2333 46) 48),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3548,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z947,Z4053,Z947,Z947⟩,Z1736,(R Z2618 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3721,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1884,Z2759⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,Z1375,(R u46 Z2135 46),(R u120 Z2903 120)⟩,⟨⟨Z739,Z3969,Z739,Z739⟩,Z1525,(R u48 Z2386 48),Z3335⟩⟩,⟨⟨⟨Z162,Z3602,Z162,Z162⟩,⟨Z982,Z4088,Z982,Z982⟩,Z1763,Z2661⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3780,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1148 71),(R u46 (R u6 Z1925 6) 46),Z2787⟩,⟨⟨Z609,Z3907,Z609,Z609⟩,(R u91 Z1411 91),Z2201,Z3096⟩,⟨⟨(R u1 Z804 1),Z3991,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1571 91),Z2422,Z3385⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1028 u5 5),Z4120,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1812,(R u120 Z2684 120)⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,(R u57 Z1234 57),(R u7 Z1977 7),Z2823⟩,⟨⟨(R u6 Z650 6),Z3929,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1452 u61 61),Z2269,Z3211⟩,⟨⟨Z863,Z4011,Z863,Z863⟩,(R (R u32 Z1613 32) u64 64),(R u57 Z2499 57),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z919 u27 27),Z4037,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1705,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4152,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1851,(R Z2724 u61 61)⟩,⟨⟨Z527,Z3866,Z527,Z527⟩,(R (R Z1318 u89 89) u122 122),(R Z2059 u112 112),Z2850⟩,⟨⟨(R u7 Z706 7),Z3955,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1493 32),(R u48 (R u46 Z2340 46) 48),Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3557,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z4058,Z958,Z958⟩,Z1744,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z368,Z3742,Z368,Z368⟩,(R u7 Z1118 7),Z1895,Z2770⟩,⟨⟨Z575,Z3895,Z575,Z575⟩,Z1389,(R u105 Z2152 105),(R u120 Z2909 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3975,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1530 u96 96),(R u48 Z2390 48),Z3351⟩⟩,⟨⟨⟨Z188,Z3611,Z188,Z188⟩,⟨Z1000,Z4104,Z1000,Z1000⟩,Z1777,(R Z2672 u56 56)⟩,⟨⟨Z431,Z3786,Z431,Z431⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R u120 Z2792 120)⟩,⟨⟨Z619,Z3915,Z619,Z619⟩,Z1421,(R u105 Z2211 105),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z814,Z3995,Z814,Z814⟩,Z1576,(R Z2429 u112 112),Z3408⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3639,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4125,Z1039,Z1039⟩,(R Z1823 u44 44),Z2688⟩,⟨⟨Z471,Z3824,Z471,Z471⟩,Z1272,(R u71 Z1993 71),(R Z2831 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3935,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R Z2274 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z873,Z4015,Z873,Z873⟩,(R u1 Z1650 1),(R u57 Z2506 57),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z928,Z4042,Z928,Z928⟩,Z1716,Z2594⟩,⟨⟨(R u71 Z312 71),Z3708,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4157,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,Z2730⟩,⟨⟨Z533,Z3875,Z533,Z533⟩,(R u91 Z1353 91),(R u121 (R u105 Z2100 105) 121),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z721 71),Z3959,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,(R u48 (R u46 Z2345 46) 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z4078,Z970,Z970⟩,Z1748,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u1 Z379 1),Z3759,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R Z1904 u69 69),(R Z2779 u56 56)⟩,⟨⟨Z579,Z3899,Z579,Z579⟩,(R u32 Z1393 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z766,Z3979,Z766,Z766⟩,(R u32 Z1536 32),Z2395,Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3616,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4110,Z1004,Z1004⟩,Z1786,Z2676⟩,⟨⟨Z440,Z3799,Z440,Z440⟩,(R u32 Z1168 32),Z1958,Z2797⟩,⟨⟨(R Z628 u69 69),Z3919,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1433,Z2252,(R u46 Z3178 46)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4001,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1589 32),(R u48 (R u46 Z2437 46) 48),Z3415⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3647,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4130,Z1048,Z1048⟩,Z1828,(R u120 Z2692 120)⟩,⟨⟨Z481,Z3837,Z481,Z481⟩,Z1280,(R u71 Z2000 71),(R u120 Z2836 120)⟩,⟨⟨(R u70 Z676 70),Z3939,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2302 u41 41) u61 61),Z3246⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,(R u65 Z1670 65),Z2548,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z894,Z4027,Z894,Z894⟩,(R u105 (R u65 Z1684 65) 105),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z295 7),Z3656,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4137,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1839,Z2703⟩,⟨⟨(R u91 Z503 91),Z3858,(R u91 Z503 91),(R u91 Z503 91)⟩,(R Z1294 u58 58),Z2011,(R u120 Z2841 120)⟩,⟨⟨(R u7 Z694 7),Z3944,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1484 32),(R u48 (R u46 Z2330 46) 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z35,Z3534,Z35,Z35⟩,⟨Z937,Z4049,Z937,Z937⟩,Z1730,(R Z2615 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z4166,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z552 u44 44),Z3880,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u121 (R u105 Z2109 105) 121),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z730 71),Z3966,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R u48 Z2383 48),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z4084,Z977,Z977⟩,Z1757,Z2655⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3775,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1142 71),(R u46 (R u6 Z1920 6) 46),Z2784⟩,⟨⟨(R Z601 u5 5),Z3904,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1405 91),(R (R Z2196 u41 41) u59 59),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u1 Z798 1),Z3984,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2419,Z3380⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3623,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z4116,Z1022,Z1022⟩,Z1799,Z2681⟩,⟨⟨Z450,Z3806,Z450,Z450⟩,(R u57 Z1223 57),(R u7 Z1973 7),Z2819⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3926,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1445,Z2263,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z856,Z4006,Z856,Z856⟩,(R (R u32 Z1610 32) u64 64),(R u57 Z2493 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z902,Z4032,Z902,Z902⟩,Z1699,Z2583⟩,⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z4148,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1848,Z2713⟩,⟨⟨(R u91 Z516 91),Z3862,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1309,(R u120 Z2040 120),Z2846⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,(R u46 Z2335 46),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3550,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z951,Z4054,Z951,Z951⟩,Z1741,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3722,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1110,Z1886,Z2760⟩,⟨⟨Z563,Z3884,Z563,Z563⟩,(R u32 Z1386 32),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u120 Z2906 120)⟩,⟨⟨(R u32 Z742 32),Z3970,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1526,(R u48 Z2387 48),Z3337⟩⟩,⟨⟨⟨Z163,Z3603,Z163,Z163⟩,⟨Z986,Z4089,Z986,Z986⟩,Z1768,Z2662⟩,⟨⟨Z421,Z3782,Z421,Z421⟩,(R u71 Z1150 71),(R u70 Z1935 70),Z2788⟩,⟨⟨Z612,Z3908,Z612,Z612⟩,Z1415,Z2203,Z3097⟩,⟨⟨(R u1 Z806 1),Z3992,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1572 91),Z2424,Z3386⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z4121,Z1034,Z1034⟩,Z1815,(R u120 Z2685 120)⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,(R u57 Z1235 57),(R u7 Z1978 7),Z2824⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3930,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1453 u61 61),(R Z2270 u112 112),Z3231⟩,⟨⟨Z866,Z4012,Z866,Z866⟩,Z1640,(R u57 Z2502 57),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z923 u27 27),Z4038,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1707,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4153,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,(R Z2725 u61 61)⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2093 105) 121),Z2858⟩,⟨⟨Z709,Z3956,Z709,Z709⟩,(R u32 Z1494 32),(R u48 (R u46 Z2341 46) 48),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3559,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z4060,Z963,Z963⟩,Z1745,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z2771⟩,⟨⟨Z576,Z3896,Z576,Z576⟩,Z1390,(R (R Z2169 u110 110) u122 122),(R u120 Z2910 120)⟩,⟨⟨(R u32 Z751 32),Z3976,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1531 u96 96),(R u48 Z2392 48),Z3352⟩⟩,⟨⟨⟨Z189,Z3613,Z189,Z189⟩,⟨Z1001,Z4106,Z1001,Z1001⟩,Z1778,(R Z2673 u56 56)⟩,⟨⟨Z433,Z3787,Z433,Z433⟩,(R u71 Z1156 71),(R u70 Z1947 70),(R u120 Z2793 120)⟩,⟨⟨Z622,Z3916,Z622,Z622⟩,(R Z1427 u96 96),Z2214,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1578 91),(R Z2430 u112 112),Z3410⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4126,Z1041,Z1041⟩,(R Z1824 u44 44),Z2689⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,Z1274,(R u71 Z1994 71),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z667 70),Z3936,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,Z2276,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z875,Z4016,Z875,Z875⟩,(R u1 Z1653 1),Z2511,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z929 91),Z4043,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1721,Z2595⟩,⟨⟨(R u71 Z313 71),Z3710,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4159,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z538,Z3876,Z538,Z538⟩,(R u91 Z1356 91),(R u121 (R u105 Z2102 105) 121),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z723 71),Z3960,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,(R u46 Z2346 46),Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z4079,Z972,Z972⟩,Z1749,Z2647⟩,⟨⟨(R u1 Z382 1),Z3760,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),Z1905,(R u120 Z2780 120)⟩,⟨⟨Z580,Z3900,Z580,Z580⟩,(R u32 Z1394 32),(R (R Z2192 u41 41) u44 44),Z3052⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3980,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1537 32),Z2396,Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3617,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1005,Z4111,Z1005,Z1005⟩,Z1789,Z2677⟩,⟨⟨Z442,Z3800,Z442,Z442⟩,(R u32 Z1174 32),(R u7 Z1965 7),Z2804⟩,⟨⟨(R Z632 u69 69),Z3920,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1434,Z2253,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,Z4002,Z845,Z845⟩,(R u32 Z1593 32),(R u48 (R u46 Z2439 46) 48),Z3417⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3651,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4131,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1830,Z2693⟩,⟨⟨(R Z495 u27 27),Z3839,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1286,(R u71 Z2002 71),(R u120 Z2837 120)⟩,⟨⟨(R Z682 u110 110),Z3940,(R Z682 u110 110),(R Z682 u110 110)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2315 105),Z3247⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,(R u65 Z1673 65),Z2554,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z4029,Z896,Z896⟩,Z1693,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z296 7),Z3658,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4138,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1840,Z2704⟩,⟨⟨(R u91 Z506 91),Z3859,(R u91 Z506 91),(R u91 Z506 91)⟩,(R Z1295 u58 58),(R u48 Z2016 48),Z2843⟩,⟨⟨(R u7 Z695 7),Z3945,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1485 32),(R u48 (R u46 Z2331 46) 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3545,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z939 91),Z4051,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1731,(R Z2616 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4167,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,Z2753⟩,⟨⟨(R Z553 u44 44),Z3881,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 Z1373 91) u123 123),(R u105 Z2112 105),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z732 71),Z3967,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R u48 Z2384 48),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z4085,Z978,Z978⟩,Z1758,Z2656⟩,⟨⟨(R u65 Z405 65),Z3776,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R u46 (R u6 Z1923 6) 46),Z2785⟩,⟨⟨(R Z602 u5 5),Z3905,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1409 91),(R u105 Z2197 105),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3987,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1550,Z2420,Z3382⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3625,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z4117,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1800,Z2682⟩,⟨⟨Z457,Z3810,Z457,Z457⟩,(R u57 Z1225 57),(R u7 Z1974 7),Z2820⟩,⟨⟨(R u6 Z644 6),Z3927,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),Z2264,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z858,Z4009,Z858,Z858⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2496 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4034,Z905,Z905⟩,Z1701,Z2586⟩,⟨⟨(R u71 Z302 71),Z3665,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z4150,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1849,(R Z2721 u61 61)⟩,⟨⟨(R u91 Z519 91),Z3863,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1316 u89 89),(R u120 Z2043 120),Z2847⟩,⟨⟨(R u7 Z703 7),Z3951,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,(R u46 Z2337 46),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3553,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z952,Z4056,Z952,Z952⟩,Z1742,(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3724,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1113 7),Z1890,Z2761⟩,⟨⟨Z567,Z3885,Z567,Z567⟩,(R u32 Z1387 32),(R u105 Z2145 105),(R u120 Z2907 120)⟩,⟨⟨(R u32 Z745 32),Z3973,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1528 u96 96),(R u48 Z2388 48),Z3339⟩⟩,⟨⟨⟨Z164,Z3606,Z164,Z164⟩,⟨Z994,Z4102,Z994,Z994⟩,Z1769,Z2663⟩,⟨⟨Z424,Z3783,Z424,Z424⟩,(R u71 Z1152 71),(R u70 Z1938 70),(R u120 Z2790 120)⟩,⟨⟨Z616,Z3911,Z616,Z616⟩,Z1416,(R u105 Z2207 105),Z3098⟩,⟨⟨(R u1 Z809 1),Z3993,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u91 Z1573 91),Z2425,Z3388⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z4122,Z1035,Z1035⟩,(R Z1820 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z466,Z3820,Z466,Z466⟩,(R Z1237 u27 27),(R u71 Z1988 71),(R Z2829 u56 56)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3933,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1456,(R Z2271 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z868,Z4013,Z868,Z868⟩,(R u1 Z1644 1),(R u57 Z2503 57),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z924 u27 27),Z4039,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1710,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1079,Z4155,Z1079,Z1079⟩,Z1860,(R Z2726 u61 61)⟩,⟨⟨Z530,Z3873,Z530,Z530⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2096 105) 121),(R u120 Z2886 120)⟩,⟨⟨(R u71 Z717 71),Z3957,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2342 46) 48),Z3319⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z964,Z4061,Z964,Z964⟩,Z1746,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R Z1901 u69 69),(R Z2776 u56 56)⟩,⟨⟨Z577,Z3897,Z577,Z577⟩,Z1391,Z2170,(R u120 Z2911 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3977,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1533 u96 96),Z2393,Z3353⟩⟩,⟨⟨⟨Z190,Z3614,Z190,Z190⟩,⟨Z1002,Z4107,Z1002,Z1002⟩,Z1780,(R u120 Z2674 120)⟩,⟨⟨Z434,Z3789,Z434,Z434⟩,Z1158,(R u70 Z1950 70),(R u120 Z2794 120)⟩,⟨⟨Z625,Z3917,Z625,Z625⟩,Z1428,(R Z2221 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1579 91),(R Z2431 u112 112),Z3412⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3642,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4127,Z1043,Z1043⟩,(R Z1825 u44 44),(R u120 Z2690 120)⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,Z1275,(R u71 Z1997 71),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z670 70),Z3937,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),(R u46 Z2278 46),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z878,Z4018,Z878,Z878⟩,(R u1 Z1656 1),Z2541,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z4045,Z931,Z931⟩,Z1722,Z2600⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3712,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4160,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1874 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z548,Z3877,Z548,Z548⟩,(R u91 Z1365 91),(R u121 (R u105 Z2104 105) 121),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z726 71),Z3961,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,(R u46 Z2348 46),Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4080,Z973,Z973⟩,Z1751,Z2649⟩,⟨⟨(R Z391 u41 41),Z3762,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u7 Z1129 7),(R u6 Z1912 6),(R u120 Z2781 120)⟩,⟨⟨Z590,Z3901,Z590,Z590⟩,Z1395,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3981,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1538 32),Z2398,Z3375⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3618,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1006,Z4112,Z1006,Z1006⟩,Z1794,(R u120 Z2678 120)⟩,⟨⟨Z443,Z3801,Z443,Z443⟩,(R Z1186 u56 56),(R u7 Z1967 7),Z2806⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,Z1436,Z2257,Z3199⟩,⟨⟨Z847,Z4003,Z847,Z847⟩,(R u32 Z1595 32),(R u48 (R u46 Z2450 46) 48),Z3418⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3652,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4133,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1832,Z2697⟩,⟨⟨(R Z498 u27 27),Z3840,(R Z498 u27 27),(R Z498 u27 27)⟩,(R Z1291 u58 58),(R u71 Z2003 71),(R u120 Z2838 120)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,Z1481,Z2317,Z3257⟩,⟨⟨Z886,Z4023,Z886,Z886⟩,(R u105 (R u65 Z1675 65) 105),Z2557,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z4030,Z897,Z897⟩,Z1695,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z297 7),Z3660,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z4139,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1846,Z2707⟩,⟨⟨(R u91 Z510 91),Z3860,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1306,(R u48 Z2022 48),Z2844⟩,⟨⟨(R u7 Z697 7),Z3946,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R u48 (R u46 Z2332 46) 48),Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3546,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z942 91),Z4052,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1733,Z2617⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z1883,Z2758⟩,⟨⟨Z557,Z3882,Z557,Z557⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2117,(R u120 Z2902 120)⟩,⟨⟨Z735,Z3968,Z735,Z735⟩,Z1517,(R u48 Z2385 48),Z3333⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨Z981,Z4087,Z981,Z981⟩,Z1760,Z2657⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3778,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1146 71),(R u6 Z1924 6),Z2786⟩,⟨⟨(R Z604 u5 5),Z3906,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u91 Z1410 91),(R u105 Z2200 105),Z3095⟩,⟨⟨(R u1 Z802 1),Z3988,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1560 u27 27),Z2421,Z3384⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3629,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4118,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1803,Z2683⟩,⟨⟨Z459,Z3811,Z459,Z459⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z2821⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3928,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1451 u61 61),Z2265,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z860,Z4010,Z860,Z860⟩,(R (R u32 Z1612 32) u64 64),(R u57 Z2497 57),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z4036,Z911,Z911⟩,Z1704,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4151,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1850,(R Z2722 u61 61)⟩,⟨⟨Z522,Z3864,Z522,Z522⟩,(R (R Z1317 u89 89) u122 122),(R u120 Z2049 120),Z2849⟩,⟨⟨(R u7 Z704 7),Z3952,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1492 32),(R u46 Z2339 46),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3555,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z954,Z4057,Z954,Z954⟩,Z1743,Z2630⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1116 7),Z1892,Z2762⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,(R u32 Z1388 32),(R u105 Z2147 105),(R u120 Z2908 120)⟩,⟨⟨(R u48 Z746 48),Z3974,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1529 u96 96),(R u48 Z2389 48),Z3341⟩⟩,⟨⟨⟨Z187,Z3609,Z187,Z187⟩,⟨Z998,Z4103,Z998,Z998⟩,Z1775,Z2667⟩,⟨⟨Z425,Z3784,Z425,Z425⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R u120 Z2791 120)⟩,⟨⟨Z618,Z3912,Z618,Z618⟩,Z1417,(R u105 Z2209 105),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1575,Z2427,Z3390⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3637,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z4123,Z1037,Z1037⟩,(R Z1821 u44 44),Z2687⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,Z1269,(R u71 Z1991 71),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1457,(R Z2272 u112 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z870,Z4014,Z870,Z870⟩,(R u1 Z1647 1),(R u57 Z2505 57),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z926 91),Z4041,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1715,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3707,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4156,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1864,Z2729⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,(R Z1321 u122 122),(R u121 (R u105 Z2098 105) 121),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z720 71),Z3958,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2343 46) 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,Z4062,Z967,Z967⟩,Z1747,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z376 1),Z3758,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R Z1903 u69 69),(R Z2777 u56 56)⟩,⟨⟨Z578,Z3898,Z578,Z578⟩,(R u32 Z1392 32),Z2188,(R u57 Z2927 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3978,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1534,Z2394,Z3359⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3615,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4108,Z1003,Z1003⟩,Z1784,Z2675⟩,⟨⟨Z437,Z3791,Z437,Z437⟩,Z1163,(R Z1952 u110 110),Z2796⟩,⟨⟨(R Z627 u69 69),Z3918,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1429,Z2251,Z3158⟩,⟨⟨(R u65 Z830 65),Z3998,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1584 u96 96),(R Z2433 u112 112),Z3413⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3645,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4129,Z1045,Z1045⟩,Z1826,(R u120 Z2691 120)⟩,⟨⟨Z478,Z3835,Z478,Z478⟩,Z1277,(R u71 Z1999 71),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),(R u46 Z2285 46),Z3245⟩,⟨⟨Z880,Z4020,Z880,Z880⟩,(R Z1661 u41 41),Z2545,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z933 91),Z4046,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1725,Z2606⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,⟨(R u70 Z1095 70),Z4161,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1875 u5 5),(R Z2750 u125 125)⟩,⟨⟨(R Z550 u44 44),Z3878,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u121 (R u105 Z2106 105) 121),(R u120 Z2893 120)⟩,⟨⟨(R u71 Z727 71),Z3962,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,(R u46 Z2354 46),Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z4081,Z975,Z975⟩,Z1752,Z2650⟩,⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u46 (R u6 Z1914 6) 46),(R u120 Z2782 120)⟩,⟨⟨Z596,Z3902,Z596,Z596⟩,(R u91 Z1403 91),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z792,Z3982,Z792,Z792⟩,(R u32 Z1543 32),Z2399,Z3376⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3619,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z4113,Z1013,Z1013⟩,Z1796,(R u120 Z2679 120)⟩,⟨⟨Z446,Z3803,Z446,Z446⟩,(R u120 Z1196 120),(R u7 Z1968 7),Z2817⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1439,Z2258,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z849,Z4004,Z849,Z849⟩,(R u32 Z1608 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3422⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3653,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1054 u69 69),Z4134,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1836,Z2700⟩,⟨⟨(R Z499 u27 27),Z3841,(R Z499 u27 27),(R Z499 u27 27)⟩,(R Z1292 u58 58),(R u71 Z2004 71),(R u120 Z2839 120)⟩,⟨⟨(R u7 Z688 7),Z3942,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1482 32),(R u105 Z2320 105),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z889,Z4025,Z889,Z889⟩,(R u65 Z1679 65),(R Z2562 u58 58),Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441140 ok2441140)
