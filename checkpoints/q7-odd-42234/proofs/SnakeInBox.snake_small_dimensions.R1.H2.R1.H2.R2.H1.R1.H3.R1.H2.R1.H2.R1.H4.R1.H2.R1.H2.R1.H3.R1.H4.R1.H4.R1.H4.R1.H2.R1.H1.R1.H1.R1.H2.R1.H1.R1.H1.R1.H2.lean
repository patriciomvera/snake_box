import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2438090 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 974947) (lf 286727) (lf 286727)) (node (lf 1026915284114751620) (lf 12885991488) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691372719) (lf 53332555817045)) (node (node (lf 1187977) (lf 14093884496544365527102) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 12885426193) (lf 7449468971) (lf 7449468971)) (lf 13758931139) (lf 1144036915530023070)) (node (node (lf 84628054252200188107210760) (lf 3211543) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 828761849185206420) (lf 102266795671606) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832771277) (lf 6913024071)) (node (node (lf 4228112407) (lf 3391829) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 128658162139236) (lf 105015911211163) (lf 105015911211163)) (lf 12544182333624451366932) (lf 139104127639757))) (node (node (node (lf 565253) (lf 135255098540210) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 16107217008) (lf 2751782949) (lf 2751782949)) (lf 9371810785588483047582) (lf 123709890977997)) (node (node (lf 10403111059) (lf 1148553160883421374) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 16107044881) (lf 35737416622121) (lf 35737416622121)) (lf 15503843527) (lf 141302345474265)) (node (node (lf 50031738724379) (lf 3227941) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802102669479) (lf 123157785346106) (lf 135802102669479) (lf 135802102669479)) (lf 14027448523) (lf 6913040425)) (node (node (lf 35736342732825) (lf 3375457) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 990910679573102740) (lf 69826572574827))) (node (node (node (lf 368669) (lf 7919566904) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 12885426183) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 8265136760400524181660)) (node (node (lf 99516071190675) (lf 3162371) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 126454038577176) (lf 3959873587) (lf 3959873587)) (lf 50033081294923) (lf 6913024035)) (node (node (lf 981871590655615122) (lf 3506485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772715033) (lf 139650862661696) (lf 31339772715033) (lf 31339772715033)) (lf 14027448525) (lf 131407546245323)) (node (node (lf 8264866511433774596240) (lf 3359091) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 53332287332377) (lf 140203907735759))) (node (node (node (lf 647199) (lf 14020088513050138345532) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 16107044871) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3260685) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638579221) (lf 16107044904) (lf 31339638579221) (lf 31339638579221)) (lf 1053955576194228418) (lf 6778806309)) (node (node (lf 14832345243) (lf 3440961) (lf 14832345243) (lf 14832345243)) (node (lf 105565532897460) (lf 16912449622) (lf 105565532897460) (lf 105565532897460)) (lf 5839151171) (lf 68726792478821)) (node (node (lf 12013854883) (lf 3359103) (lf 12013854883) (lf 12013854883)) (lf 35738356211743) (lf 104576584825607806998102042) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204357) (lf 1007699) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 1089622) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117023) (lf 51133398294557)) (node (node (lf 1204243) (lf 141304358953183) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 704529) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 53332690018337)) (node (node (lf 119309428007063) (lf 3375385) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638441930803) (lf 119858981978166) (lf 34638441930803) (lf 34638441930803)) (lf 15906611405) (lf 127008828350631)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 128658296356966) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330785989) (lf 132507057823917))) (node (node (node (lf 1613957) (lf 974935) (lf 1613957) (lf 1613957)) (node (lf 2751766537) (lf 17046741118) (lf 2751766537) (lf 2751766537)) (lf 35738356228129) (lf 139103053766869)) (node (node (lf 7748434236364146507923) (lf 141304358904033) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 17046683665) (lf 106114751783085) (lf 106114751783085)) (lf 14564253893) (lf 8302034753247350751392)) (node (node (lf 10404368998033204142098) (lf 3424553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9076653869361651925158) (lf 131953878499386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13893198023) (lf 7584129065)) (node (node (lf 87046200935750735069642768) (lf 3514795) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 103367511432038939215151126) (lf 69826438324327))) (node (node (node (lf 1417361) (lf 8389615675) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 704519) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 9298167940976408625308)) (node (node (lf 117110136283283) (lf 3227907) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282405043) (lf 139648178307096) (lf 12282405043) (lf 12282405043)) (lf 12175328513094859710530) (lf 15772459235)) (node (node (lf 1946378261) (lf 3424567) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 125358553464916) (lf 35737953542169) (lf 35737953542169)) (lf 132506252353743) (lf 131407411962059)) (node (node (lf 1335331) (lf 3539315) (lf 1335331) (lf 1335331)) (lf 139100905971885) (lf 15101272277) (lf 131407411994799))) (node (node (node (lf 1695889) (lf 139104127525053) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 87421443301523) (lf 3211535) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464596172608782356) (lf 102266661453876) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448837) (lf 7315693605)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 126458467762266) (lf 1531963) (lf 1531963)) (lf 14698586323) (lf 68727060930637)) (node (node (lf 1351717) (lf 3506559) (lf 1351717) (lf 1351717)) (lf 34638576148527) (lf 121510733439179) (lf 141303419363537)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 15033475168) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 68725987057749)) (node (node (lf 5570207763) (lf 141304358756543) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 15033171985) (lf 11745452199) (lf 11745452199)) (lf 15369674949) (lf 12986944728738600452128)) (node (node (lf 119309428007061) (lf 3195163) (lf 119309428007061) (lf 119309428007061)) (node (lf 93696104730989123407855654) (lf 128655075131446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5436465223) (lf 1108016365720846534)) (node (node (lf 14966579355) (lf 3178841) (lf 14966579355) (lf 14966579355)) (node (lf 35738222026805) (lf 131957099724906) (lf 35738222026805) (lf 35738222026805)) (lf 121510599237781) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 8523800631) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 327687) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238511067168) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 141304224686273) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544912) (lf 100065759117336) (lf 864788446912544912) (lf 864788446912544912)) (lf 14027366537) (lf 9445746396616225063072)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653868811560468630) (lf 12885606464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714439) (lf 61030211084331)) (node (node (lf 106113677910169) (lf 3178861) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187741) (lf 1777753) (lf 110620845065368920025317422))) (node (node (node (lf 1679533) (lf 8255266907) (lf 1679533) (lf 1679533)) (node (lf 3288703019) (lf 15033171975) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 53332690034719)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 12885426216) (lf 12550856883) (lf 12550856883)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 4093911069) (lf 3391803) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 138552693194836) (lf 3825639449) (lf 3825639449)) (lf 16175079633) (lf 1071986469458690250)) (node (node (lf 3422871587) (lf 3219847) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401697948) (lf 123159866671256) (lf 140203773452463))) (node (node (node (lf 1433759) (lf 1153060608667254972) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 327697) (lf 15906349229) (lf 15906349229)) (lf 15235375299) (lf 140202833862863)) (node (node (lf 711652314142883974) (lf 3326223) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103915996995749) (lf 119858847760436) (lf 103915996995749) (lf 103915996995749)) (lf 7315497029) (lf 130307497681061)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 94905178124557991190806554) (lf 139652607492186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14698569875) (lf 110016382146554406048989228)) (node (node (lf 55528894308389) (lf 327685) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 122610245001371) (lf 132507057660081)))) (node (node (node (node (lf 1597603) (lf 2023603) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 15436128358) (lf 819750800901554310) (lf 819750800901554310)) (lf 7084410014100092207262) (lf 68725718556749)) (node (node (lf 10134659219) (lf 1153061708850118878) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 15435874321) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 141302345490653)) (node (node (lf 7969822190145161576596) (lf 3211553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015777091751) (lf 105565599039546) (lf 105015777091751) (lf 105015777091751)) (lf 7449731147) (lf 1108016365720617126)) (node (node (lf 8191210140627843104918) (lf 3490139) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 139654083887216) (lf 68723570860085) (lf 68723570860085)) (lf 8117540287063797563540) (lf 9298240007368015970476))) (node (node (node (lf 684626317392527492) (lf 17114783927) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102815948431523) (lf 12214255623) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 1157564759124345024) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 10201251864) (lf 3691421747) (lf 3691421747)) (lf 118760544960648) (lf 6778806339)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825655861) (lf 126456722931776) (lf 3825655861) (lf 3825655861)) (lf 53331750412365) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 3309935) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 6510288983) (lf 132507192090799))) (node (node (node (lf 647185) (lf 68726792364093) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 15435874311) (lf 7315267629) (lf 7315267629)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 15033172008) (lf 12550824083) (lf 12550824083)) (lf 129206509461699) (lf 8634112179769926238370)) (node (node (lf 6241624093) (lf 3309887) (lf 6241624093) (lf 6241624093)) (node (lf 106115288719541) (lf 15301640278) (lf 106115288719541) (lf 106115288719541)) (lf 6107603027) (lf 1071985919098699946)) (node (node (lf 11476967587) (lf 3441021) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 52232909905947) (lf 9372022478413690945710))) (node (node (node (lf 139273) (lf 69826438225983) (lf 139273) (lf 139273)) (node (lf 3288719399) (lf 12214255633) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 1144037465621479630)) (node (node (lf 1253401) (lf 3277077) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 128654940913716) (lf 101716973625493) (lf 101716973625493)) (lf 13758980293) (lf 125909249589412)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (node (lf 103916399648923) (lf 131956428636256) (lf 103916399648923) (lf 103916399648923)) (lf 51132995624981) (lf 132507057873069)) (node (node (lf 125905692565667) (lf 12214902838) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405495) (lf 999920078253801626) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 286739) (lf 974931) (lf 286739) (lf 286739)) (node (lf 1026919682161262724) (lf 14227767301) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115691372703) (lf 68725987057755)) (node (node (lf 1319057) (lf 14093884494345342271550) (lf 1319057) (lf 1319057)) (node (lf 4228243495) (lf 12886089792) (lf 4228243495) (lf 4228243495)) (lf 14295802051) (lf 1843297)) (node (node (lf 84122774184073) (lf 3227927) (lf 84122774184073) (lf 84122774184073)) (node (lf 846776247694688404) (lf 105565330604086) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906513101) (lf 7449927751)) (node (node (lf 6375596055) (lf 3424597) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 131956697071716) (lf 102816351084699) (lf 102816351084699)) (lf 12544200348022960848916) (lf 139104127639725))) (node (node (node (lf 1122437) (lf 2023543) (lf 1122437) (lf 1122437)) (node (lf 3288670247) (lf 16912449541) (lf 3288670247) (lf 3288670247)) (lf 9371806279240076607646) (lf 139103322218715)) (node (node (lf 14161207443) (lf 141304359002353) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 16107315312) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 123709890896033)) (node (node (lf 50031738740763) (lf 3309861) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 125356808634426) (lf 105015642841239) (lf 105015642841239)) (lf 14027448519) (lf 925799)) (node (node (lf 53330676293661) (lf 3408225) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 52232775721043) (lf 69826572574823))) (node (node (node (lf 630813) (lf 8523849851) (lf 630813) (lf 630813)) (node (lf 129205167055019) (lf 12886007872) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728441) (lf 9298167940976811344028)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405347) (lf 128653061865496) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 7181459523)) (node (node (lf 981886983818403986) (lf 3522869) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825655849) (lf 14227783764) (lf 3825655849) (lf 3825655849)) (lf 123709085573325) (lf 131407546245291)) (node (node (lf 8265006124671624773776) (lf 3391859) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 5973385241) (lf 140203907735727))) (node (node (node (lf 9961593105864873607174) (lf 1711436585126035516) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 16107233392) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 47832447049751) (lf 3293453) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834773) (lf 16912449576) (lf 33538661834773) (lf 33538661834773)) (lf 1679437) (lf 59930162520133)) (node (node (lf 10805813397) (lf 3522881) (lf 10805813397) (lf 10805813397)) (node (lf 101717040857240) (lf 17046683734) (lf 101717040857240) (lf 101717040857240)) (lf 5839151123) (lf 68726792478797)) (node (node (lf 15235080355) (lf 3383707) (lf 15235080355) (lf 15235080355)) (lf 69823350956087) (lf 122610379350227) (lf 141303419363565)))) (node (node (node (node (lf 1335429) (lf 1007667) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 14630469637) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 68725718605901)) (node (node (lf 1543675923) (lf 141304358953151) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 1187926) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 53332555800609)) (node (node (lf 88520954912905) (lf 3408153) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772796951) (lf 123157516910646) (lf 31339772796951) (lf 31339772796951)) (lf 8707854109071898132676) (lf 135805726941383)) (node (node (lf 14966595743) (lf 3408215) (lf 14966595743) (lf 14966595743)) (node (lf 846779546229620890) (lf 131956831289446) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510330785941) (lf 139104396091597))) (node (node (node (lf 188423) (lf 974903) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 1187975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738222010401) (lf 121510733455517)) (node (node (lf 1220629) (lf 141304358904001) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 17046839422) (lf 132503030849709) (lf 132503030849709)) (lf 13356277897) (lf 9445746397716005191840)) (node (node (lf 87421711769747) (lf 3162411) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925142) (lf 138550948364346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14966972619) (lf 827433)) (node (node (lf 87046201075363972919820304) (lf 3424613) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 95507501207548606221221916) (lf 103367511405016791359471638) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 8523833451) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 1106006) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545760) (lf 1826911)) (node (node (lf 99516339658901) (lf 3260675) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550840499) (lf 12080021544) (lf 12550840499) (lf 12550840499)) (lf 113813212455107) (lf 15369789635)) (node (node (lf 4093878299) (lf 3506487) (lf 4093878299) (lf 4093878299)) (node (lf 4362543157) (lf 126458065109076) (lf 4362543157) (lf 4362543157)) (lf 15101206733) (lf 131407411962027)) (node (node (lf 2617548835) (lf 3252619) (lf 2617548835) (lf 2617548835)) (lf 139100905971869) (lf 123709622493337) (lf 140203773485263))) (node (node (node (lf 1302663) (lf 140754468831452) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 14161600707) (lf 123710025195727)) (node (node (lf 100615582834835) (lf 3244303) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363446580124630417428) (lf 105565196386356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241787981) (lf 6778560549)) (node (node (lf 14832345237) (lf 3227973) (lf 14832345237) (lf 14832345237)) (node (lf 94905178124558541550665770) (lf 128657491050586) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14295916739) (lf 68727060930605)) (node (node (lf 29139809902627) (lf 3539327) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148511) (lf 121510733439131) (lf 141303419363505)))) (node (node (node (node (lf 1597575) (lf 13651140118577370775602) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 15301640197) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 53332555767837)) (node (node (lf 1812127763) (lf 140204310388927) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 15033573472) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 12986944728738332016672)) (node (node (lf 119309428072601) (lf 3244315) (lf 119309428072601) (lf 119309428072601)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6376005711) (lf 1108016365720846502)) (node (node (lf 12819095703) (lf 3359067) (lf 12819095703) (lf 12819095703)) (node (lf 68723839311931) (lf 138554169589866) (lf 68723839311931) (lf 68723839311931)) (lf 119311307415701) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 7986798679) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 1105960) (lf 96218878664867) (lf 96218878664867)) (lf 11806208974138999439392) (lf 139103322218709)) (node (node (lf 29139004497941) (lf 141304224555201) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080961229026328720) (lf 102264782405656) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 118761216065732) (lf 1859683)) (node (node (lf 120407060603027) (lf 3309867) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515577) (lf 119859653066816) (lf 1515577) (lf 1515577)) (lf 16040845519) (lf 59930565173323)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 53332287348821) (lf 132507192090855))) (node (node (node (lf 918828892453732484) (lf 8255266875) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 15033491552) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 53332690001999)) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 14227767336) (lf 12282388643) (lf 12282388643)) (lf 129206375243971) (lf 15504007331)) (node (node (lf 6241394717) (lf 3440955) (lf 6241394717) (lf 6241394717)) (node (lf 4362543145) (lf 139652204838996) (lf 4362543145) (lf 4362543145)) (lf 8855446076609906966672) (lf 1071986469458690218)) (node (node (lf 6644097059) (lf 3375485) (lf 6644097059) (lf 6644097059)) (lf 9298023808194401632412) (lf 1794139) (lf 8855513644349823500462))) (node (node (node (lf 1695903) (lf 139104060407996) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 1187880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8338874188302428700867) (lf 140202833862815)) (node (node (lf 819738705199775878) (lf 3178773) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103915996995733) (lf 123157382692916) (lf 103915996995733) (lf 103915996995733)) (lf 7315628109) (lf 130307497435301)) (node (node (lf 2214846491) (lf 3162443) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 125359358771296) (lf 105016045559979) (lf 105016045559979)) (lf 981901281160872082) (lf 132507057873125)) (node (node (lf 55528894341157) (lf 1089576) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 120410684874907) (lf 1153054011731837136)))) (node (node (node (node (lf 873787397950718084) (lf 1859795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035923583015338118) (lf 15704342533) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9371810785588751548590) (lf 68725718556701)) (node (node (lf 10403094675) (lf 1153061708850118846) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 15436226662) (lf 16040583343) (lf 16040583343)) (lf 12027736546106338197510) (lf 141302345490649)) (node (node (lf 7969822190145161576584) (lf 3277089) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015777091735) (lf 116560715481146) (lf 105015777091735) (lf 105015777091735)) (lf 6375989319) (lf 9076870067985174806694)) (node (node (lf 1318945) (lf 3277149) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 139654889193596) (lf 68723570860077) (lf 68723570860077)) (lf 990910679573217428) (lf 9298226494919463764140))) (node (node (node (lf 237585) (lf 16577781943) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 12214919222) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 139103053717709)) (node (node (lf 83417800140907063963435012) (lf 1157564759124213952) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 119856968712216) (lf 3959857203) (lf 3959857203)) (lf 118761216065672) (lf 6778806307)) (node (node (lf 120409073901723) (lf 3375413) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558569) (lf 128655746220096) (lf 35737953558569) (lf 35737953558569)) (lf 62128917192781) (lf 58830516477995)) (node (node (lf 123708011454621) (lf 3342703) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021037) (lf 53332287348761) (lf 140203907735783))) (node (node (node (lf 385031) (lf 1711436586065690716) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 15436144742) (lf 7315234853) (lf 7315234853)) (lf 6644359235) (lf 69825498701855)) (node (node (lf 47830433718291) (lf 3178765) (lf 47830433718291) (lf 47830433718291)) (node (lf 6863008549520194945170) (lf 15301640232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 129207314800843) (lf 1876069)) (node (node (lf 10805813403) (lf 3350935) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974297) (lf 15435874390) (lf 101717107974297) (lf 101717107974297)) (lf 5704933443) (lf 1941613)) (node (node (lf 12013838499) (lf 3473789) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 104576584825608357357961290) (lf 1974385))) (node (node (node (lf 270353) (lf 14093884496544902529118) (lf 270353) (lf 270353)) (node (lf 4228259887) (lf 12215001142) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 1008928926708908190)) (node (node (lf 48930482233365) (lf 3293461) (lf 48930482233365) (lf 48930482233365)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (lf 14832738507) (lf 1062975421309026468)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (lf 51133264076821) (lf 139104127639781)) (node (node (lf 125906229436579) (lf 12482723845) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 990912328639266970) (lf 1153054011731607728))))) (node (node (node (node (node (lf 548883) (lf 974899) (lf 548883) (lf 548883)) (node (lf 1026919682631049348) (lf 14228168788) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200686117047) (lf 51133398294605)) (node (node (lf 1450129) (lf 115457101795695841518534718) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 14227767313) (lf 7449468967) (lf 7449468967)) (lf 15369543875) (lf 53332690051161)) (node (node (lf 101715094462613) (lf 3277079) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163456660) (lf 116560447045686) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738501) (lf 131407143526599)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 138553766936676) (lf 855787295844221098) (lf 855787295844221098)) (lf 12544200349672429617172) (lf 139104396091621))) (node (node (node (lf 1220741) (lf 1040503) (lf 1220741) (lf 1220741)) (node (lf 2751782921) (lf 16912523388) (lf 2751782921) (lf 2751782921)) (lf 1581121) (lf 123709890977949)) (node (node (lf 12013756563) (lf 141304359002337) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446953) (lf 16912449553) (lf 62126769446953) (lf 62126769446953)) (lf 1035941177349128326) (lf 141302345474209)) (node (node (lf 50031738707987) (lf 3162407) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642742935) (lf 126456320278586) (lf 105015642742935) (lf 105015642742935)) (lf 14966989007) (lf 843817)) (node (node (lf 53330676293657) (lf 3440993) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 52232775720983) (lf 69826572574799))) (node (node (node (lf 9887797121271134814212) (lf 8389615723) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 14227767303) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728433) (lf 9298167940976811278492)) (node (node (lf 99516339626131) (lf 3195139) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840803) (lf 131951596797976) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 7181459491)) (node (node (lf 1286173) (lf 3359031) (lf 1286173) (lf 1286173)) (node (lf 3825655833) (lf 119860995244116) (lf 3825655833) (lf 3825655833)) (lf 15101206735) (lf 130307900334251)) (node (node (lf 8265006124671624741008) (lf 3424627) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472877) (lf 6510288921) (lf 140203773485287))) (node (node (node (lf 1302673) (lf 141304224653533) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 69825364451359)) (node (node (lf 84022336846697872777953286) (lf 3326221) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286613) (lf 17046683688) (lf 33538930286613) (lf 33538930286613)) (lf 5436448843) (lf 59930162520101)) (node (node (lf 12684894365) (lf 3547567) (lf 12684894365) (lf 12684894365)) (node (lf 105565532897432) (lf 123159932829786) (lf 105565532897432) (lf 105565532897432)) (lf 6107586627) (lf 68726792478765)) (node (node (lf 12013887651) (lf 3408255) (lf 12013887651) (lf 12013887651)) (lf 69823350956079) (lf 122610379350219) (lf 132507192107217)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 14630821978) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309471) (lf 68725718605853)) (node (node (lf 1812111379) (lf 141304358887647) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 14295867589) (lf 12986944728738600517712)) (node (node (lf 101715094446217) (lf 3490073) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930775) (lf 125356540198966) (lf 34638441930775) (lf 34638441930775)) (lf 1695823) (lf 135805726941351)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 138553901154406) (lf 855786745484361882) (lf 855786745484361882)) (lf 117112149942421) (lf 139104396091565))) (node (node (node (lf 319495) (lf 8523800679) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 10200743943) (lf 1400875) (lf 1400875)) (lf 11806208975238779568176) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 141304358772929) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607919) (lf 10200875032) (lf 132504104607919) (lf 132504104607919)) (lf 14564335815) (lf 9445746397716005126304)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076626847213796245654) (lf 139650460008506) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040714443) (lf 925737)) (node (node (lf 106113677910173) (lf 3391851) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 103367511432038939215052822) (lf 69826438324271))) (node (node (node (lf 1417373) (lf 8523833435) (lf 1417373) (lf 1417373)) (node (lf 1053944579064422562) (lf 14630469639) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 53332690034775)) (node (node (lf 117108525703317) (lf 3293443) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170915) (lf 12214255656) (lf 12148170915) (lf 12148170915)) (lf 120410416455883) (lf 15369789603)) (node (node (lf 6241361947) (lf 3522871) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 128657088397396) (lf 31339638497305) (lf 31339638497305)) (lf 16174948557) (lf 131407411765419)) (node (node (lf 2885984291) (lf 3449251) (lf 2885984291) (lf 2885984291)) (lf 7084401006900703232156) (lf 14564368537) (lf 140203773485231))) (node (node (node (lf 1433735) (lf 140754468831420) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 100615985504407) (lf 3260687) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464594523139899412) (lf 116560312827956) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315529805) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3342661) (lf 14832607389) (lf 14832607389)) (node (lf 94905178124558541550665754) (lf 131956025983066) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14295916691) (lf 68726792429645)) (node (node (lf 55528894275619) (lf 1187973) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 121510733373595) (lf 132507191877809)))) (node (node (node (node (lf 1335443) (lf 2023651) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 15301910628) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 68725987057741)) (node (node (lf 5570224147) (lf 140204310257855) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 15301640209) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 12986944727638820388896)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104703966975552176150) (lf 138550679928886) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7449747535) (lf 1071983720075411622)) (node (node (lf 14966579351) (lf 3391835) (lf 14966579351) (lf 14966579351)) (node (lf 33539064504365) (lf 139653681234026) (lf 33539064504365) (lf 33539064504365)) (lf 121510330671253) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 7986667575) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 123709890928797)) (node (node (lf 46731190542357) (lf 141303419248833) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080969475564880016) (lf 105563317338136) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 972891882010476680) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953558581) (lf 123158187999296) (lf 35737953558581) (lf 35737953558581)) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 123708011454623) (lf 3162479) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 5973401685) (lf 140203907735787))) (node (node (node (lf 253969) (lf 8255135803) (lf 253969) (lf 253969)) (node (lf 7315234859) (lf 15301640199) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 69825498701911)) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 704552) (lf 12282388627) (lf 12282388627)) (lf 129207314784459) (lf 15772442819)) (node (node (lf 4093878293) (lf 3522875) (lf 4093878293) (lf 4093878293)) (node (lf 4362543129) (lf 14630469718) (lf 4362543129) (lf 4362543129)) (lf 1728595) (lf 1071986469458493610)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 52233044189211) (lf 9372026984762365821102))) (node (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 140202699612367)) (node (node (lf 819742003801809030) (lf 3195157) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 100344827939109294114947140) (lf 129757741859012)) (node (node (lf 2214846487) (lf 3260747) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559963) (lf 126458870415456) (lf 105016045559963) (lf 105016045559963)) (lf 1744981) (lf 139104396091627)) (node (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216672799) (lf 999920078253867210) (lf 1153054011731837104)))) (node (node (node (node (lf 172037) (lf 1859763) (lf 172037) (lf 172037)) (node (lf 1035927981531652230) (lf 15704563818) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 9371810785588751548574) (lf 105180088500219139439820828)) (node (node (lf 12013707411) (lf 1153061708849987774) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 15704342545) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13893165251) (lf 123710025179297)) (node (node (lf 7969822190145161560200) (lf 3293473) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 135802505339063) (lf 12482953274) (lf 135802505339063) (lf 135802505339063)) (lf 7449731143) (lf 7584145509)) (node (node (lf 35736342749209) (lf 3342685) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 972894631594852500) (lf 9298240007367613317292))) (node (node (node (lf 368657) (lf 139654554501302) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 12482723847) (lf 129205167038635) (lf 129205167038635)) (lf 106115691323553) (lf 139103053717661)) (node (node (lf 83418980732527781374738436) (lf 1157564758318907584) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 123155503644696) (lf 3557187619) (lf 3557187619)) (lf 118761216049288) (lf 7181492323)) (node (node (lf 120409073868947) (lf 3391797) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 12396644407632502292496) (lf 109412288176133265261609034)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 5973401625) (lf 132507192058063))) (node (node (node (lf 647175) (lf 1711436586065690684) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 5570650179) (lf 52232909938767)) (node (node (lf 47830836387863) (lf 3195149) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 15435874344) (lf 1482805) (lf 1482805)) (lf 129207314768067) (lf 7315693667)) (node (node (lf 10537361557) (lf 3375425) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719513) (lf 15704342614) (lf 106115288719513) (lf 106115288719513)) (lf 5704933395) (lf 62129722712165)) (node (node (lf 15235063971) (lf 3506557) (lf 15235063971) (lf 15235063971)) (lf 35738356244511) (lf 104576584825608357357961242) (lf 7584211053))) (node (node (node (lf 401425) (lf 14093884496544902529086) (lf 401425) (lf 401425)) (node (lf 7449485359) (lf 12482723857) (lf 7449485359) (lf 7449485359)) (lf 11953940561512599404548) (lf 1144037465621479582)) (node (node (lf 84628054252200188107210772) (lf 3326229) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 846777897163571364) (lf 138550545711156) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906480331) (lf 129757741613220)) (node (node (lf 4228112411) (lf 3342673) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 139653010145376) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429731908) (lf 130307900350669)) (node (node (lf 125906229502117) (lf 12483338298) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405471) (lf 999919527894007962) (lf 1153054011597390000))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1007715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 704517) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 68725718605909)) (node (node (lf 1712273) (lf 141304358953199) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 14228267092) (lf 7449600047) (lf 7449600047)) (lf 117111747289283) (lf 53332690018385)) (node (node (lf 101715631349911) (lf 3293463) (lf 101715631349911) (lf 101715631349911)) (node (lf 1499191) (lf 12214517814) (lf 1499191) (lf 1499191)) (lf 15906480325) (lf 131407143526567)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221082) (lf 139653278580836) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307530389) (lf 132507057823949))) (node (node (node (lf 1351813) (lf 974951) (lf 1351813) (lf 1351813)) (node (lf 3288670245) (lf 17046683653) (lf 3288670245) (lf 3288670245)) (lf 35738356260921) (lf 121510733455565)) (node (node (lf 14161240211) (lf 141304359002305) (lf 14161240211) (lf 14161240211)) (node (lf 91882494582086001678942224) (lf 16912621692) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027382981) (lf 9445746397716005191888)) (node (node (lf 10404224882845128286226) (lf 3309863) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 7010591510958326464662) (lf 128655343566906) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040730831) (lf 925797)) (node (node (lf 87045020344130017658339344) (lf 3490145) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 103367511432038939215151174) (lf 69826572574767))) (node (node (node (lf 1286289) (lf 8389615707) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 14228185172) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 9298154428528259072156)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 138548666662936) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 15504023779)) (node (node (lf 2214830107) (lf 3408183) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 123159530176596) (lf 35737953542185) (lf 35737953542185)) (lf 16174948559) (lf 130307900137643)) (node (node (lf 8265006124671490523280) (lf 3506547) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472861) (lf 12691792317210438565912) (lf 131407411994831))) (node (node (node (lf 1433745) (lf 141304224522429) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 69825364418639)) (node (node (lf 84023517438318590189256710) (lf 3162383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782372) (lf 100067638165556) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315497035) (lf 7315693637)) (node (node (lf 14832378013) (lf 3178821) (lf 14832378013) (lf 14832378013)) (node (lf 105565532881048) (lf 125358956118106) (lf 105565532881048) (lf 105565532881048)) (lf 6107586579) (lf 68727060930661)) (node (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956063) (lf 122610379350171) (lf 132507192107185)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 15033171973) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866551) (lf 53332555767885)) (node (node (lf 3422724115) (lf 141304358887615) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 15369609413) (lf 12986944728738600517664)) (node (node (lf 119307280490633) (lf 3162395) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680279) (lf 126456051843126) (lf 34638307680279) (lf 34638307680279)) (lf 5436465227) (lf 131407143297191)) (node (node (lf 12819095707) (lf 3490135) (lf 12819095707) (lf 12819095707)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 121510599237829) (lf 139104127590605))) (node (node (node (lf 581639) (lf 8523800663) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 10201653272) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 139103053766813)) (node (node (lf 29139004465171) (lf 141304224686305) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607917) (lf 98966247473176) (lf 132504104607917) (lf 132504104607917)) (lf 14564335813) (lf 9445746397715736690848)) (node (node (lf 120407194837147) (lf 3244331) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651826838) (lf 116561118134336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966972615) (lf 1925227)) (node (node (lf 123705863954589) (lf 3457387) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187757) (lf 103367511432038389123694614) (lf 69826438291535))) (node (node (node (lf 1679517) (lf 8523833403) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 14630838362) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 69825498701915)) (node (node (lf 117110136316053) (lf 3326211) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 12482723880) (lf 12148170899) (lf 12148170899)) (lf 129206509478091) (lf 15772475619)) (node (node (lf 2214830101) (lf 3359035) (lf 2214830101) (lf 2214830101)) (node (lf 3825639465) (lf 131955623329876) (lf 3825639465) (lf 3825639465)) (lf 132506252353741) (lf 129207851638955)) (node (node (lf 6644080675) (lf 3187075) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697964) (lf 15101272217) (lf 140203773452495))) (node (node (node (lf 1695879) (lf 140754468700348) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 123710025195679)) (node (node (lf 100615985488019) (lf 3293455) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608667668) (lf 12080300084) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755205) (lf 130307497681093)) (node (node (lf 8117414157133615939732) (lf 3162439) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 94905178115550791936065562) (lf 138553095848026) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698569923) (lf 68726792429613)) (node (node (lf 29140078370853) (lf 10201636888) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 122610245066955) (lf 141303419347121)))) (node (node (node (node (lf 1597587) (lf 2023635) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 15435874309) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 68725987057693)) (node (node (lf 5570256915) (lf 140203773386943) (lf 5570256915) (lf 5570256915)) (node (lf 12819226791) (lf 15302008932) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 123710025212121)) (node (node (lf 7969714099905612644488) (lf 3178785) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 93696104730989123407757334) (lf 139650191573046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5302214727) (lf 1108012517094375590)) (node (node (lf 14966841503) (lf 3440987) (lf 14966841503) (lf 14966841503)) (node (lf 33539064504349) (lf 138554572243056) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573217476) (lf 8855504637150434525356))) (node (node (node (lf 1630343) (lf 17114783975) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 1157564759124345056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 116558433779736) (lf 1466419) (lf 1466419)) (lf 114362498449544) (lf 7181475939)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813337) (lf 125357211287616) (lf 31339772813337) (lf 31339772813337)) (lf 1712209) (lf 61030076801099)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 48934106603545) (lf 132507192090831))) (node (node (node (lf 385041) (lf 2072701) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 6644342851) (lf 53332690001951)) (node (node (lf 7822230220957683957892) (lf 3547567) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824099) (lf 14630469672) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 15772442787)) (node (node (lf 6241361941) (lf 3277117) (lf 6241361941) (lf 6241361941)) (node (lf 3825541145) (lf 15033172054) (lf 3825541145) (lf 3825541145)) (lf 5839167571) (lf 1062978719843958954)) (node (node (lf 11208532131) (lf 3416479) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 51133398278171) (lf 9372026984762097385646))) (node (node (node (lf 927837191354318982) (lf 2089087) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719403) (lf 12080783412) (lf 3288719403) (lf 3288719403)) (lf 46734412128323) (lf 140202699612319)) (node (node (lf 819742003734659206) (lf 3227925) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447573) (lf 126455917625396) (lf 103916265447573) (lf 103916265447573)) (lf 14027432139) (lf 129757741858980)) (node (node (lf 4228128799) (lf 3457357) (lf 4228128799) (lf 4228128799)) (node (lf 103916399648939) (lf 128657893703776) (lf 103916399648939) (lf 103916399648939)) (lf 48933972369429) (lf 132507057873101)) (node (node (lf 99517413499043) (lf 12080685108) (lf 99517413499043) (lf 99517413499043)) (lf 96111964126363120197550110) (lf 999920078253867162) (lf 1085498367919390896)))) (node (node (node (node (lf 303109) (lf 1728691) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 16107044869) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751483038) (lf 123709890978005)) (node (node (lf 14161191059) (lf 1153061708313116862) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 15704662122) (lf 1450033) (lf 1450033)) (lf 15503777987) (lf 123710025113761)) (node (node (lf 1269787) (lf 3178789) (lf 1269787) (lf 1269787)) (node (lf 101717107859607) (lf 119859250413626) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 843877)) (node (node (lf 53330676293663) (lf 3318163) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 990909030104334484) (lf 1957999))) (node (node (node (lf 630801) (lf 729145) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 12483354682) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 9298167940976811344076)) (node (node (lf 86321931657363) (lf 1157563658807279808) (lf 86321931657363) (lf 86321931657363)) (node (lf 3557187603) (lf 125354526933016) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 6913024067)) (node (node (lf 837756402579759250) (lf 3424565) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4362543159) (lf 138551351017536) (lf 4362543159) (lf 4362543159)) (lf 12396716465226540220432) (lf 109412288176133265261609002)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 6510288981) (lf 132507192058031))) (node (node (node (lf 385055) (lf 1711436586065559612) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 15704580202) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 47832447000599) (lf 3244301) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538930286643) (lf 15704342568) (lf 33538930286643) (lf 33538930286643)) (lf 981897982156300482) (lf 6778806341)) (node (node (lf 12684861595) (lf 3408193) (lf 12684861595) (lf 12684861595)) (node (lf 106115288703129) (lf 16107044950) (lf 106115288703129) (lf 106115288703129)) (lf 6107619411) (lf 68727060930667)) (node (node (lf 11476983971) (lf 3539325) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 104576584816600607743361050) (lf 7584211025))) (node (node (node (lf 663569) (lf 14093884496544902398014) (lf 663569) (lf 663569)) (node (lf 4228243499) (lf 12483436602) (lf 4228243499) (lf 4228243499)) (lf 11953940565910645915652) (lf 1144037465621381278)) (node (node (lf 84628054252196339615170568) (lf 3162391) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846777897163571348) (lf 139650057355316) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432133) (lf 1892455)) (node (node (lf 6375596059) (lf 3375445) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (lf 12544200349672429731860) (lf 130307900350637)) (node (node (lf 810742502000967812) (lf 12885426181) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200686117051) (lf 1810525) (lf 1007735))))))
set_option maxRecDepth 524288 in
private def p2438090 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc029813d05b218bc6064bf58aea302c5bd8bf906fa1d1c11e8a931422300c1d983bd00a613ec5fa8837107221ac5cf8b751616228c5ea4bf595262fe41be823d1422302c5bd8c03077a014c27d8bd117e9300e6058b7b17f20df43a38c0318162dec5fc837d0e9a1d1c121823d1526294c50884fb00a6058460e8c23082601dc2958bd11131308e5fc837d0e8e302c5bd823d1526284427d805302c230743a68bd11135302e1be8bf90486091411e8a9314a62844421884716fa2d9426e84db09aa2ffc00d807700a6302c09e82d9082605b41c34c1d903221b44458386981b0e1c0cb85f698170df45fc8243048a2a4c5298a111086211c5be8b6509ba308400d8bfd827a17da5facbf906fa1d343a3824317ea2dec43883731802226c5be4bf59526294c421884716fa2d94610889897d7037c1894383982e26221beca1114a62fe4122837d17fe2d944238b7b10362fac5088a5317f209141be8bff18150df65fc8243047a2a4c5298a1106fa0e0c5be8843109a2dec5b2813b027a04d403b8bf517ce014c3a8862d0a6617d21c1c37d17f2090c11e8a9314a628441c18b7b108e2d9409d813d026a30845fe8bf500a617d43a5c5090ea10e0e5fc837d070630343a58873183e1dd46044c0397a621c23a5cbf906fa0e0c6068a93142205845f38c030e9621b4443882098072fe45498a1102c20e045f38c1d16f21d443678c0686fb308c5fc8c0d180617f45b2884d16fa211c5bd837d184e1dec4328775113220dc5d14c279846303460185fd16ca21345be884716f61d4443686cf184b228c6044c23980617f4605cb65109a302c5be437d86fa0e1c40c88730e8622821bec37d10de222c43987451041300e5fc823d048a090c6018b65108e2dec606884d16fa308c6128beb97d61d42612c743111a21b2611c81d0e8a21b4448838698330e1c40c889a98072a4c5298a110bf630845be884316f6300c3178052981b2fe412182451526294c508837b181a2df460c8b7b108e2d945ff85fd184319dc33a8076983330345be8bf906e60ddc5498a111822306460e8b79180e307e41b86cf1041307645187b51136306e40a87509833206c6058750982f23644bf4c0d97f20dec122823d1526294c5088843109a2dec5b283bd00a6300e31685fb17ff15c42b7801a97f32a4c5088bf917fe206c40e838b180630345be8843109a2dec5b283bd077617ec609c62d00a530366018bf917fe20741c5838d10362a4c5298a11082610445fe80770eaa30445bd884716ca19d42fe4c0397f22ffc40e838b071a2a4c5298a1118022df4209841100ee133c26d8c0c97ff2fe45498a5314222ffc5be8c1717fa1d64601838b07120b5c16c8c130035300e5298a9317fe2df460b8bfd0eb21d4c5fc8a111822303c5bd884716ca136c03b841118060e3260bcbff16fa2fe45498a531422104c1c4838d103e0b5c16c801b181e1d5c6088b7b108e2d9433b85fc98230ef45f34c0f9526284426e84d3181b2d944238b7b077a0eec0294bff97f22a4c5298a11108621345bd8b6517fe1374600838b18070b5c16c801a9803210c5bd83bd18052ffe3ab8be7077a18bc1c5881f0bf52fe65498a5314222ffc0af8bf9027604f45fa8c0517fa2df44218c0316f62f9c6004c058ea61d6413884fd00a52fe65ff815f152628445b28c05108e2fe25ffca9314222ffc09e813116ca21344238b7d16f62f9c5e8886c97ff2a4c5298a1117ea303409d813517fe006c16b8385181e1d4c3ac8be709b62dec03b884318213036606814102c22d944238b7b10e62fae3ba877b17d530365b2884716f621345be8a1114a62fd4549812d17ce30325ffca9314a6284409d813517ee13745f3875916f6210c5ff4c15852e079a609ca9314a6137426c8b6500ee2134608c41116f9303e0c78a9314a6284414d80770f9614b45be8c01108621345bd8b65026a2f9a602cb65108e2dec4268b7d18022a4c5298a1102be0eec02984d309f6133c602813700361b5c606c75318171ed43e28c0996f2301e3918b74980b2d944238b7b109a2df45498a5300ee1f343a986c910d62dcc451872716f1300e5498a11108621345bd8b65077613540294c019526294c50887570eaa1b5436b801b027a04dc5b2884d17ff2df45fec7cd0f9601da5fdc8e9118f011446388dc97f32f9c5bd48c19182001a5fbc6d509ba1d5a5fac6d50dae006a5f9c007008a23044e788da97db2fb44734bf190962df45f7cbd110dd25ce4b98bed939e25e25f5cb7917d31c9c5b94be78f061e040294be589b619d42fa4be385960eb41c34be190620fb443e4bdf874621725eec49d09ae11ca5edc00700c623144e888e897b323a403148d391a627625ebc46708c61d425eac82b10821c8c19f8b3c97a722945e8c8a3179f2de45e6c72d15b12f2e24886f89793033c2ce4bc78e461c9c5ba86c716e52f165cf884097872f0c59c872316792f0e5e18b13067e21025e1c84117830cfc5dfc723161d2ef657b8bbb8e462bea5dcc34b16052ede5d68bb596062ece1a98acc97632d2c5d7c723169d2eb61a1833f15a12eae2d88b9f175312442cb4ba7974a2c0c1a58ae6974b0ce419f8aea97472e8c5bf872317052e8e38f872717152e865ac85b916e52e7e5cf8b430b722d1a5cfc5bf0b6a2d5a5cec0250136057409f806500a5) (q (ReplayFast.packedGroup 6 0xf3e1e8804d079d33be0eb831f060133b62b485f6989b22c46758c390f163132675c86f10da18f46394c898a9e322261cc3c7187133a628184ff0de9339e3df8ce584261c4a670cce119c718dc3c7886a99c33144435886d0c7230e266fcbf109bd337628480530c721e6a66dc7bf0ff53356024804b010e1e6c3fe4cd199a21e3c3c88cd499b31b1c37c4cd799a21e343c58cd59826014c669c3c710dd3346435886d078a304e3178c12999f1f042a387fa999b101444e4ccb8b9e1aba664c3c305fd331e2508710998b0e3c40e82fe99870d2c6174cc18b72210265fc5b518a932f63ad86f499771eec3894cb987da320265bca1b0ec2284a65ac26d00a532ce2d8884099631acc657c2070e2532b636787109957216c654cc3313a5329e32a8ca590620f8c43f4ca3939a2632650c9e31311326e1e583c91935327e3648820993b0d444204c7591fe273c48b45138a2631d264dc78b00a51616010801d0b09326616583ad05f923c61a28c3e91a3018c46888f0992f0e641b649819302275c4d145858c2216123d7c82d0f5e21ea64ac13d0719324e3c3805299230f0c4374929939a24a2647c8d310bd32363c28c8b89221bd2644c7870ff931ce3c58c72990f20e42028c4291a7234c49f4c8591a6260a62dc3f918b5320e168840f070d320632a882f10fd31fe3e7889898fb20944204c7b9866268260bc29700ed278660b89e0910b198c3d5888498f324f44af4c778cb21a4c63ac51510f524f64eb893c98e71e34029490d93522432638c63118df12342cb4c6d926a243e4e7890e98d7065c2104c6990fe147c43e4c6785960e1a632c063025223a4488c9d11221318e16883b3070d318616888390656110c1c34c5f8b4e147443d4c5d87720e1a62dc2d10655316617d86fa98ab008400e8c5498af124c0294c558aae1602629c39310bd31463c88052989f1eec44d4c4d8c7621aa625c9d713a93126619893a984b008400e8c24988f0ffc5f14c458c9e21fa621c2c906b20caa620c8ab089d30fe4158840987715a461d4c3d89ba17f261dc61f0bed250e46b894298730f1402948d591aa261261bc985128326a44a04c3593ae2602619c9e313c130c6301885e985f20a44204c2d86d6253e46c894e9857229c4354c29892212f2613c77b10d920ce4c689cd13cd1266419855f0cba12642d34c1d86b23072612c5590b01308e363871698431eec3fd4c1d87861142607c8a718170f0c4364931936e24c2603c2bb07320b9a601c16d0c8a13ec28487568b27124c2c9830307822fe61df805297e313ec6034bef8df21bdc283878900a50dfe298837e97a31f442988076978f09143ac4bc38d6e1d7439f48878f661d622f4c82510f90dfe14d807686ef0ddc5bb884516f6212c5be837f17de17a4443837f06ee2ddc4258b7d108a2dec4288b651526294c50883bd0776014c5e185f70bf2205c2668bc711412f0e1bb8b77108a2dec2f4888710962df41ba88a1113e20dc61245e986ee2ddc4288b6517a204d44258b7d14a62a4c6108411110e0dfc4228b7b142217a41dd80531786226c43588370f1630225e8c37716ee21145bd884b16fa2844549885116ca0dfc4438a53184210445e88c19113621ac1de83bb102e014c27e85fa910f0ddc5bb884b16fa221c5298a9310a22d9461087c317f22de2443c37f06ee2ddc4258b7d108a2dec4288b651526294c443888f178e14b42fc837510dd221e1bb8b7710962df444387cf0f823022443c37f06ee2ddc4258b7d108a2dec4288b65152628445f885e9077a014c6018817110e17d4603c4fd10d50de640f83790bed300e1bb8b7710962df44228b7b113a229c59a85e907722bcc1a588a316f20dfc4288b650ffe300c2fb85691789300e1bb8b7710962df44288b651526294c09d807717f31f446034bf186ee2ddc4228b7b077617a61bf837716ee21145f88b7a86ff0ddc5bb884b16fa21145bd885116ca2a4c5298a110c5a18bc02983bb0bd220641bf8bc717f22f0c44e4bf99842179c5e9c23507112f1e209841100ed2f0e1bb8b77108a2dec4258bd316f90dfe2f482d914a6284416b801b103e20641bb8b7710a22d944228b7b10962df433a84d70bfa0dfc5e9889c8bd30ddc5bb884516f621445b2862d152628443178053077618a44258b7d0ffe294c2f48385070e099411a813b0bce01dc43688a711462de45e188a10f9e301a5e1c83710722e7c5e145e98bd20ddc5bb884516f621445b2862d1526284431780530776212c5be8a530826104403b8c2117f20e2c2f58bc7106e222c43687910f1a2e8a600c6cd10412ffe3e088a311312f1e4228b7b10a22d943168a93142218bc029884b16fa2f1c44c87c116f221b43c88be897f308e41c08bff0bf917a61bb8b77108a2dec4288b650c5a2a4c508862f00a60eec4258b7d14a617a42f285ed07160e1c13282350826307403b852d11322f1e41088a3178e2de25fac0ab0afd0df60f486fa86ef0ddc5a38c0117ea2df21bbcc0b16f60df45fc823d152628441bb84fb0c7a014a1bbcc0b16f630045be8bf906fa1d3c3a38243048a08f45498a53142221cc4358c0f06ee0dec1b983b3077a006c029856d099e13e441080770b3e222404c80c3038e0662600cc0b16f60df45fc8243048a08f45498a53142221346008b6509ba136c26a8bff0036) (ReplayFast.packedGroup 6 0x29da6c3c5cf14dd36162d88c2e9a8b2a3c023804b0c8219142e68d449b0720dc44c4d818f0a34926a4c087010a35226a2cd451aff2a8c6bec72d14e535166be8aab1146021c0428d451a7d35f62c785ff104a2a4c3278a6f0b622a2c2af8d7f139a26944f38d7c9aff021c040898d0b4e125c25b4d7d909a193c34781a515061a3464083d9104a21ec0428083193a29dc1e1844d11621f7c5514d7b98f61a3a6bcc8a71999269e4d489a69adb21143af885a9ad3005c09e8d269acb0d9417f48978b7e21022f1c89715462a2c2f18d6914de33fc6b24d699ada35a454185e301060204067835f0b9a04726bbc38f10bd35b66b68a769aeb21241cc885e9adb2a2c44b8aa30bc635946b5c34f14e535960438081185e1c9c2d88d649ad32a2c44b8aa30bc61c9c6ba8a9699ab0cfc61f4c539092314a44bcd69112e22ac34c8a931506262654585b91311225e6b58d691516178c2ff8897150602146b687b519aa35d60438081092212f42d885cd185e0d545374d6f881e226a46ccca11341225e0438085010623646b7844f112e1fea6b9c34314e535be199835f1ae523666ba8a7b154e021c04280830092011c53b8d6f112e0ffc3fc8a7f07aa1d6c424839908a223644304d6f9aea29ec55380850106113c226838f11b2021c042885f10c621143ad8a9f0f6a1fe246cc3330c96274c46c8d6f151e30bc33685b9152535d60428083080a113c199835d1ae729bc6b8c5bd185d35be423855f105235bc4c989c10bba204c08f82b9058229dc6238a7e9adf35b43dd87b515361af454f4d6d810e02143fd4d6b8bc601a403286290c6619ea6b4c5e300d2019433f861f0d01359e04380810e56359625e8491152d358e654885e9ac332a443d4d5f9896268a6aec2b905cd356e16883849ab30f6444d4d5781920c0a67ec5c519f935561b080cf06c9354e6a888209a7f021c04287fb10ca1fda69ac84b1a69344605b82ea929327344a44d0793d223542be4c1d8d9e1d4244ac5c319f91a5e04280831839178e03480650bc61a5c33f45e38096011c2f186490cda191a2f1ca8715161a5c54985b30bc6222441c889514f602140418d07089e2a0c19f8c2e8bc7019434b8a8715162a4c2d98d3f1456178c2e88d1105920b3c07b8c2f059229ec042808301020ccc19f811515060bcc45384509a2316cc53b8cc3185e2a0c19988a71a21352e4c789a91295178e2f1882100ca01a434b867b0bce2a1c5458a930b6634fc0428083145627b46a588a71a9e1b2c366801b0ba2354c22883c314ee34446174d53822204240544d51802a005c36c4d4f9a2e2a5a6a6c98b13ae270a1c1c5a7070615f26a5ca83150e2a2c54985b31313346c61746978d2e26226a4c7fb1a8b1ff43dd87851a7b350454d4989950e2a2c69e864b0bfe26246a1ca6f151616d4694c8291a51350638f8a969a7f35045438a8b0b6a34f432585ff00d2019433f8d3f150626245378c2f19f702140418333068a33ea4c4c5b51052155c04380830102045c0558d3112fe23644c48d369a7f16d44148083010234fa6a0ca87151616d44148d3d0106020403480650096011c34c867f0c92229c5418d3f99fa29bc461811a9a7b2a1c32585ff01b22a2c2ab8087010220a42da85a9131223644bf857d08ea12f2434c087010212f22f1ca8b0bfe021c040806900ca28ac025804713da178c32386810c8234f4452869710d2351454385b5010e020c0408a2b13da34fc5378117013e350a69fca87103e21b469f8d31015602dc53b8303009227b453982010e5a1e145514d3f92fe23644c4864b10522a1c2ab8087010234de2d38497097521a62f1804b008e190434b864700ca01a434088a51a7a207c40d8817150e2a2c2ab864b0bfe21a469b8d3f14de16dc6a08d4b1a92262446c897f0afa11d467c86f5152d352e19985b7185d35261958a7b1a8f20a406f85a89a83019451580a301e134fe54380870106020451589ed1a7e350408b8d458146350e00d846b08ca12d269fca8b010602040328a2b105216d469f8117023a028c1ad80f69a7f155c0418081015634fa69bca871516155c3258083010234dc53788290b6a350c0558d411a7f34c417b897f0236236406c8d3e9a87020c04080651456045c08e831b014603da6a0c04713da027c06b4d3f931216a269bc5b7071e20a469f8a83080a0f0c53d8a77068a037c15c80b70b5234dc1744d3f905216dc67e4d3d803200542f185729a771e7c3fb4d398aae15f269bcca1127534d63d0887a9a6715c409f4d318aae15fa697c2150e3534b610a87169a57188c4374d2999fe2102693c4e10bf93496451886c9a47228c4354963885e235e46b89629a43195443d4d1f990a218268ec2c10625346e1a98a729a330d642284d178e5629ca68ac56111812516422876110b924264a289e3121123164e888c497f72fec0314d1385720c4a688c08501060d2c19c8cfb150502ce05982e89a1f0d2c15d839105cd308604380851146308246dc8db008933e604380850e4e33e2686c64b0d59342e19c8c3e9a1330bc5454d07866630ba682c3ff0899340e2ab8d01816e15fa67fc35714e533f61aa884091870ccc42048c19186230267dccf514f533e63fe8aa299ef1c9c5514cf5880a113a679c3a310bd33c605b82e8937311d425b43d180c61ec4477899f1371))) (q (ReplayFast.packedGroup 6 0x18e477806291c323b4031404591ca011246fc8df0089233e4708044800f233c00348cd919a001a465c8cb000d232646480069c931c8c712c72515c12f1e36b8bc68b2700a42c946a1906a1a8263bc82518ed354e0528d529a7f15c469f4d698ae235a266bc8b119ad383e4188e0e9bab1b247124d21905e348264dc785193533be1698cee9973213c65c4c61881e31826e5c0371b9536ee1698dd49a930d746dd4c5d859631724c6c83b1319339e4518d4899871b4c6734be18b72330a5e8c03717a1039e01580e6910f1b3c44342a780fa0a9a0d3c07b034d06ae03d81aa835301ec0d440bd803a02f2107c84f17c107d600f81f481cb00ac072402d805a083a24dc02f093511f6010847c88ff008423f453d80fe14f229fc07f0a7d02ee00e80ba9c8f210c5ef4e45908617a26bcc8391af1129601b84a48aa7021c2a940d3804a034a06ac02501a9035e01280d68567021415942b1810a0ac215ac085056906fe04181be838b020c0e24039806200e20e3c083038d070604181c086ff00dc1bf40f1806603c207ac03301e903ce01980f2843b00d410e4219806a086207bc03301ed081601382048387020c0e1421b806a086a24ac0290929080601382008407009c10141ff804e07fa6f1c0831bc536a627c8da8869306941a4842e9c8705b43248e4180a20f5a71fc723169538f626d85f49c771dd44364e3989b61d4271bc4db0d9e1f1c3a84e358caa2d0a63dcc7b0d2526be4df89ae9c672eac4204e318e861bda717cb430b7a2102716c7470bf524fe4e6893e9c57171464e49ad93ae26b2709c15b089523a641b889a91bb210c70b87ab00c623a44e888dd1c261d943b180449c5317144204e27890a11ca712c77d0ea213e437a4e2383220e1a710c55f1685387e3bb877900a5387611e838491cf239c0314e1b84ca092270cc671113d385e30b8e158752217a709c85d10b60ea41d386150089384614382850621383e1fa865b10fd38360ab82e891c701144cf88e29c17197c704c55f0b4d381e422875f10b938163018b449c071fd428187fa9c03312c4c54dff9a6a32a46b64dfd837611326fdc84310b92316462800692d7272c4b54df984f609e41884df784860e126fac8111a8d25a64bd89d112d137ce1d9886c9be3066c2234def83c2077c1c24ded908e180c42d49d593ae275442e4deb8a961aa26f4c7a910f52fb629f8bed00c5379e12283849bcb121437a4de3830a056c0e04de18abe2d126efc8b51bbb15443fd4ddb80a6376624786f499270e341c2815f18091e563c48c928f271e4c02887949aa7029c6a94bc3908a2f0a4b7c9cf12dd375e414882b160d375610a83309ba7013c02687969ba315a4314886f19da10762fa827102be2fc4029441b8d8e128438b432f883a01c420d4327865e20641934dcf93b2269430b885f02a21a3a6e6c66910fd34b6369883b1a59372e206837e9b9318f431d80529b8f18dc31c80528ca7194c34985110b4d371622184370651370e0278051079937060cb841e9b7f16cc69c4dbd86020bf40b480d49b77100c076832a9b732c9c1c98b3a9b6f00a437c49c39386204a60bc035182d36d63e18411113536ce20b889c9b6309a41e64daf85760ae45804dad8bee17e423784e09b571ad435b8b8891cf273c4734da988c613826d3c02502d231ca6a6c8131a9a169a64dca1519362bd26d2c0250052167a6d1c8a111320ffc45f49b5939e26d26cfc4971b3d241603180e511da26dc4824da185760b9a6cfc0d90b55367620783309b3721143b0885a9a43210c6904d999086216a6cbc85b190a15f24c1c9cd130536563e28898935727344d54d939526187c5434d8f93b225241894d8d81920bfa4a6c965129934fe00b80a11a4d34de425887c8e9f1d3c1c64cf7814a04fa4c6c6c70d2f0b2441043838bc6021c041804700961a5c1c186410c8e1abc4578d7e87070e0c54b8cf7131a2a2a610c8a30f76360a4c6cd8d0c662a4c2dc8a8f0c9a20a42af8d8f0d2e021c0408d3f18421e7c555884d10f6279c4e6898d1a6d363e6c78a9a9b230b6c4104d8f870635026c6c5e3010e1a5c0418047009619143578383152e1c9c6c68aa3104a22a45554d8d8bc6021c34b8083008e012c32286af151e2a9c4238383152e02042ff88690e4e1c7c2ca8aa3153612ec454849715562a2c32f855f1b1a216c4ec89cd131a169c2d785bd01b2045c5374d8d810e02143ad87610fee1ecc54f43838d2e0e0c0258047137a191a6a5c6c710761c421c1c3831afa34fc55149bd810e02046144985937e26f21c1c9851a961a5c2f1808701060204023804b070621943578c290c81362e08e8a6e9a97019c03486c90d8e1f4a1c1c697151e021c04085ff1a962aac4128c8b150e156437a84750976125c54585b50cbe0e0a6a5c6f50d2e012c0238083010e178c6a588a50d5d36263918aa291b323642d34d87859e20824c2c6970bc6021c041804700961e144c286c91b0e322c3204d87915e1aba4c2c785010e0214023804b130a1b1c37a87fd115e352e2488640930b1e14043808500ce01a43ec88a30ff91a5e34b8a8a928326144a082e89a8b0f7c43e46a181be0cf46a383e31a960c4a2b9c015003215ca34bcd450d42011c0258d870c8e1a5c6c248eb91d6018a6c3c5c91a891a5e6c38355068a0d445418a7b0d2e) (q (ReplayFast.packedGroup 6 0x2f9c61c886c88f331241ec84790e422c8458d8acf15d22a3c58e47218e422e7c75b8d83147a19347528ad48e431c8442a8b4516ca2b5c5788b55151f16cc7524999951e004c007801113311c865cf872115b63a9457a4eb992ce1a32390cb9f1d721c84762cad51d4a2bba390ca3d0e423a8e3958aca8e431c846c1cea515ad1c8615d85570c021c8447288ef134225dc4c7868f17c23a5c64e85a90bba0ce463a47219d4a1ad43908d83184b3a9456e4a3d95b23a9457949fb88fa001c4b6496788b614442bf857d016213a44b347218d6a1adc56e87c515bd11e675084791d862e7c740887f13ce27944c18ca3147a3a8c7628ec70abe169c2d4872113f62b4a390c993184a18042bf85db011611643904ec793f62b52762c9fb15b51c863908ec515963ac615d89949d4727ec56b4a3d95b227ee7588bc488f33a845908b1b165a27ec51e8b2315d22c7c58e86010b663a8c43f8ec70ab2279c61a8993194636fc69885dd0bb611e405c80b10b4e16a4762817b132a049c15e88c912253b1e58d8b210b6620bc58f85591d46180453e8a3d1316268c4f285a70b521a34347887f10f614440ba828711a223844b8897d122a3b242ee8997130615f4763847b0f4614fa764c1750126051c0934ec796362c7c2ac8b210c0215f423c849a8e433b144ca82c50e423a3a762c6b50d763a3a761c84f10aa2dc24b7c86b10de0f1c5f3496788fa259c4b788c10d82126a760c3ef1209240e48188ea9d7f0b4c10d4ebd9cbe26544f24c7582ea048409281a718ea039275dc8cf12353a3e01785170936001c4b84c4998922e7c7474eb995a63a945764e8f9d1e3abe7578aca9d1f3ae47478ea515b53a3e44e8839106e3a9c7474eb99046227275bcaf315e219345774eab9232069a624ce81104a3a845cf88c3173e3aaa515c3df1456312443f4eab9d463aac75acacf1d671cac5914eab904a3aac63e8eb115b22b8c56d8ad315962b5456b82bb0abe18047598eb513cd3ace30089f314e6209443d879f0e4e2b8475989a51d6b260c47686df0af93ace346868f0a6e066c3f9844b078e31ca758c34f1d5f1cac57a4ead8abe16a2755cc7d1d533aa41a9834b15953aa6568834f15d53a9e7538343069e2b9a753cacb06722b32752c34f108128ae1c88a2a9d47213c4268b1e9d433a847518b650cbe2d5a751c64f0caa2d52750cb7d16c619345b84e9f85820c4274ec2370ea93a6e1ed839308593a661228c929d2f210474acba10e563a4e56c8e918b722b52747cc2f0e3e2d6a746c4af0fed3a2e4e78cd513993a2606883c105fd3a1e7438acd06ae2ac2743c34506862ab2742cb110ec22c32741cb7d0c062dc2740cb871cff1cac5724e7d8316070273dc4930df539e614a829903cd39de1228e1f0ea539d670f87509ce701d42958e718eb228741234e6f909221145934e6d832a03d2735c52f094939a6423884516d5399e1ef83ed160539965ca8761170d398e72f8b131a6a2c42730c191027d318e6318b910ec22e0a6dbc0271b6d397e41883ed10fd397629987d71cb701c433f4e598dae19f616688208cf319f403986789caf21244218b2c9cab15ac729c6d5104139460ca80f09c9f123425a4e4d890612d2725c19501ed36ee368871099c30bfc18282cd0401318e3af876717012f5e5b9860316cd297e58681f115cd294e5298b570b7a2af24feca5b13fa297c42d4a6b8052122c16d4a678b3a05ac2cb4a63859e15b44104a378bc6189c51b4a5f90ba0e64579860315e1296e4238849163d295e12f875294a716e42e28ab8949f033c08c4a4b939216e44eb4a33802a0b3c5194a4795e616e457742db85b600cc01a8326948700dc01a871a947f1d4450e879c94131b24504875314771bec506c1d9141907c60f88c06946f17943158a1d00a528ce0648a2f86020bfc136820093fb27f458f884710b528ae15d834703e20b9a512c4dd08e528763a882650eb1283613081fe94132f5c364849309be1d424fecb210c062c7a4f6c8b319c1006e510801a93af28244eb49d1940a27424e7ca01139d27364fc89cc939728944e549c9942227224e3ca29138d271650e89c4938727dc4e149c193de27024dfca19137d26de50a89b6935327cc4d4499f93fa267a4ccca0d1331278e41d8dba92b70fe4631407793da256a018c023006100e601180388027004c03b4011802201da007c00f00ed006e531801a93af292c00d49d1948e006a4e7ca430035273651d801a9397299c00d49c994a6006a4e3ca6b0035271652f801a938728dc00d49c1945e006a4dfca5b003526de52b801a935328cc00d499f947e006a4ccca4f0035256e515801a80db01b400d406b80d6006a01bc037003500d601a801a806300c400d406f80de006a019c033003501164ad8044800f256c00348fd92b623f2031c99f00c523364cf88cc923b267c48e4907933e241a47dc99f11f523864db88e0919f26dc46748cb936e232a4bac9b712e923264e588c89243272c49049039396240a47bc9cb11ed24b64e8892c91eb274447a492b939e24aa492c9cf124923fe4e788fe91db2734476499593ae270a4c9c9d7132925464eb895091cb278c472496593c6264a4aac96512a9263e4d4899892ef26a44c744f5937e13d2409c9c9102523be4e3881291db271440948e59382204a27ac97709e9) (ReplayFast.packedGroup 6 0x35d42ff8b430ad21cac7198b589e5b122c2cb4f238576360c17488cf011a24540944ed993ce269448c8bd90a26069c3494c9b99363c8c5be4c9b88f20da472b8ed91e5a326a616cd8304aa30b449d4c9b99362b62796c6111aea274c6198f1b10fd3cae05c82ec9e373bc478e4f19816204a22aec55d016215fa76cc36908f2395c76c4c5f8cce317a76cc3df07de0fc41ec885706d2326c56c8a7114622b4430885bf1aea274c4ee8c33134e210464e83331e3a145264dc57518491456347887b0d1a066c28a844b089e239c134891707aa05140d347298cb23c6223cc4790e522b2c53b8afd1db22bb4314886f10d61cac3968c9b15f53b76314886b10de15a476e841c9e0b21bc436879118253b6657e8af3159616fc3958a7713ee2bd46688ed89df71aec35c88c494231954788472988f20aec3948b7d16f628445498ad9109e3c6c5a385690c5221bc20e838f0c960d3c77d8f049e372b6478d8b35068e3ca62ba8bc49e372a4c5088cd1151f1cac5b947298e523c6c5474f278d921bda792c1df048d3b061f88ec09e371ca478d84789e473bc45724f218aae2d8a78fcb4107b62c5a4a0c9411a613c6e44b8ef114e627cc78d8ea89e3b195456a4f1b99a22b6c66b89038e4e2b822adc11f0bed11de2ad84770af91a2621786891081039e1898e111206039a78cc5130d193c5e3d18b389e2b156c36188ec9e271b5c11d87529e23155c2d44f0f85760e5c786c0b905d11ca623c8729109e214c5728b9b16a62e54314886b0ef61cac5c3472988f21ca47514f0b83161132784c013001e00d2783c2e902920db2781c911125a08c41b7808d02513bfe36387730ded3ade364877f0df5374636386f6945316e45b0472986d21ca45148aab15ca2d4c2b4862910de21ac20e82710e562e1c668877b1dfe0f32394cdd10e5138d63958b488e532b4c71a87289ba33adc1a78eb70c5221bc43582710ad236941b48f031e0a192c6e88ced0bea012c0348b9d0e56167c54b877b1b513c1675b862910d615a46d283691e0a1cac7838cd10ef61e1454f8d3515453c1e2b486291b4a2a5c51e8cd7170234d45c14f058c5221bc43582710ad20f340b48cb30b353c0e314886f071e15a415d8efb98ca279a75bc62910de0e3c43585691b4a0aec1b48a73083a3adc4f38c651d523b761e38c3917e2141c2fd8efb0b3d3ade31485691b4a29cc20e864b10fe0f7c5688a3d19ae3adc56f4c65927e0ba442080ab0b62166a1a4c9eb11ae27944a889e7127e0aec1ef8391069128ae1408c64883b21bc435841d0bed1ca65028a870576174c3948b4919a22cbc1ef8391068e3b7443f4729940a2a1c5158b2f19ae1ca45a7472192de18b431787209e032f9c4364eff82be05a42fd859f1dfb14ac6d44efb8136398277cc6c5118a2f641f787ad0bd13bde3d987109deb1e841074ef3869e360e15d8d829de30d3c44b4eef8ab615744604d018b8234022b3c56711912a6654c8a5917f53b9637b8ee516693bb63618eeb8aca2652772c1e91a1d3b16687822708593b0e37c86f504de07fa6c1c3951a9707bc1734981803a007c175447988f2352c4c08b5116f62bf4547cb61151e2b8a4c0cb9f13022b947528afe93032e7c7628b9f1d423b0c772898115da2b2c5798af115f2155c3008d8313ce27944f48ca31326269c2d48c2f0bba1a3c1ab834306a631d26c1c87f1cbe21ec69a83df15ce1e7c3d48afb15d62bdc3c287f50d8e20ec77549819d422e7c7728d8313023b9e56c8c25869e2f124c0c2bb0db63b0c2af8eb913023b6c6124eb98abe279c4f48983194623b44d385a7005e30bc1a78ad313e23ae2612cadf069e30ba4c0c55f1d8621fc72f887b07be1e7c7738d35184a1b1c77686011dde1e143f986f50a6e11d434689810af93bbe7528ae09ddb1b1c5828b2f169e20ec3c287f51dd71c4c37b82af042a07fa774c9a70d193b9e7528ade9d73180475c4ee58d921dec435886d0dea14140b686409dc720cc43d4ee18c0215fa76fc8d713d53b764f389e513d624fc4a888d706930ba41b68349085e051c0468173025202f447b89129db71af43d4899513ca21ea766c79f0fe5352e23c8d4b16f62bf4751cb611d9a2b8a6a5cd4b1596291c7518ed99d522102751cea31d971cb457d4ea393ee29dc6264d4b9a962df45728ecd16c5352e6a58ad50e5a1c942488b5f1d462d6a6a5cea11d86352c359880d1d962b6453989f30b723b644f38ca30b4e2f846178c9d092e2b447538aad0e0228f456e883b0e221c5c14c8c8d0faa149c24885cd09653b664f98a730d6621fc1ef8ad1147a2b7c69a8c8d15c13b5e06685a09dab0d3c769c5b9185d352e15d8ec31d962b6456b85b90abe35344ca849713ca210443d8ea70e061e7c6a58adc9d9b16e47524ecb869e210439685b90e4a2de42488b751d471e1474bc6c70de911e623c8af51d922b6a23cc67906d211e474b8afd1d922b8a74bce9715aa3b245774e979d463a847618ecb1d9a3a5c7648ad69da30fc41f78bfa9d2f3a5c7648ae49d2f0aec2af899513ca23bc4bb887f1cbe21ec1ec879f1d922b342dc871f1d2e35342d48add0666125c06c883b0e223b3e40e832a9d9b1adc7648a7313e62b7c51e8ea91d2d3b2e56c8ec9869e3a5a763c12517e53ade69a8ae0989301fc03d8692947b25bc31e863b0e43)))) (q (q (ReplayFast.packedGroup 6 0x2f9c1b78691845a1d4a28ac6551de22d0a23ccac7156a22c4562417b86d211e472b817b15fe1a4453b8aed15960da428a89e5189627f228acaf315e2193c301885706d2397c43f8ae707e20fbc1ef8eab13ba269c7148aeb10fe0f6453a8a3515e62abc1ae8a470a293aae1b489fd9d5627f279bc39b10ba09541b54ebb87e20fbc5ec44ed8d1e1a340d384ed1d751a460bd847906d2395c57f8a7715da2bcc565869113ca312c79b85ff1e7a38a45574f3d8ad22b2c3958f3c8d2305ec23c83691cae2bfc5798acb0d2238a61ab8e289e7f031c0b7469194ee2bb42b48a75146a2bcc565885706d22abc34889dd134e376c72f887f15ce0f641f883ef07be2bac1ae8a470a2a1cac2ff8f3d95ea3ce62e68ba88d2329dc5768a75146a27d45798f390c2a185c6ed8e5f10fe21ec1f883ef07be1e7c5238aef0d22231c1cd885d0eb61dbc3b28af515f21b243a98a0d09221bea79dcea710813ce653b8aed1e6f2b2c42d8eab8eb62f6e395872515ea3c1c57b4a7797b60ccc579861114ea27d45658ea906a616fc1ab8a771e6e279c4f289e91306328c62589a710be216c1cd839d15de19542ab8eaa9e6f2bcc6408aee94ef16fc3088a75146a215c1b483d907e20fbc53b89d313ba30cc4d385151bb719545774a7787b22abc308885f10b60e3c3ad844b089206dc53b89f70e561c943968af515ee2bec36382af1bb53cd653b800f002600444e14eab9b7e16a434784f1119e246c0ba81a697b7225c579417b88f205ec5ed8ae5069e2b941cc8e831aea3aac5a989d9127e36840f881e9170e3cce3928ed9171d3c8e2dc8b629d573bc45be4bdb82f60da423c8e5710ae3aac7918ad915ae180c5ed8d7507b20fc41f783df13a6277461989a715a22b6456b864f146229c419983511d221452791c34f1d5538163088e049d573aac34345138ab202c447685db039e144a343c68715b13aae0bd84791d563c0e1b4872b16e62f14781894313be27f43ad872516ea3c1e3638c8a9e070e643958b73178a36840f4872516ea3b662488cd89d5705ec23c8bc505760e6464d86031aea276449f8da105d207c46c1c1e9015621042dc8d8310362f2c7644d838b6233045ac4c9b908216e45aa4bdb8c06193c6ba8ca910fd144e28c845f17b505ee2898ae5069e326a049c17b012604a264dcc9b0a262d4c2b48ae508f219665a982bb07321cac5c38d830e562e1c32c8b528a27326c23c851315b22d1c5f6c569069e2fb2719c61d119e266a5f6cb4705760e643958b7317da360e4ec893f05d2210405585b1198312442ce4bed968e1cac5b986599aea17fc79945139936174c15d847907320da472b851317da29c44f886591e3a21fc4f389e5127e312c4a88d751c2e21741b6836b0c2a095432dc8df11ee24841a8865a98ef00444d4465b84aa28ac05e82ed039a196a515c003011a0bb432dc6e903e919664f88a7105760e644bd865910fe279c4f2893f189625446d082e91aea0db41b58253039a023430a88df11c6233c4908933122a07d4094894500be08c232cc97b146229c415d83990cb6196463b89d913a624fc4a78c3305d20db41b5887d011a28aa5f6c3691cae0d3c39e897b85760e645f6473d8ba60aec1cc873d13b2274c49f894f18660ba41b6887f011a196c094891311ee38ac05e473d8ba60aec1cc8d7510ba17fc30a873d1c6631dc43f89e713ca27a449f8951134e26046d082e906da0dac46388db119e07ac0468f2312f624ac47c805f00c205cc05e82310ebe171429f869298ef35d4616c68510812fb670b89d913a624fc4a78f068e7b0aec616451399360da423c8e570a261cf246ec9dd134e1a3a39ec68706660d4474883ed1e3a0f7c5688a3114e20fbc1f883d910ae0da429c89d913a627746518c33134e21ec28a86150c2e2b54329c65318ee14740d385ad0b4e245c2b188ff01c9194e1ef83ef07e22384468891b12fa069c34987df0a7d14e678e8a3113e229c415d83991aea385c42e86150e7a21ec4f389e9127e328c4d38ad50a7223d4463825b0ca514e6480891917b2069c29c473d8eb6385c78e8a3113e229c43cf88dd15be2b5434888c70ede2b6c36487398ea6283437b469192023b645ec8ca30a3a02562d685a7012a0392343ce911081194e17680bd0116158c2d445398d26194c288856301ca16b2289c47906d2395c64d834f015d11fe15787fc88bb1cd411840af815e21042dc8a88815f0e6415d8cc113b224fc1748da103d607a40f88d83130227744d389d31866253c4ed89af07de0fc42e988410b7211fc39680430c2e02bc0a7814906de292422e86910a262fb222ec5b90cb221e403188eb1266232411886c311da117439e875b178a2d6427ac4910df911fe2dc8a490732276449f8da103d607c415d82e91b0626044ee89a713a630cc4a789db07de0fc423f86150d0a3c8c46388db10f60dbc5ec892b0f5608c223fc5c507be0fbc1f8847f118e24645ec81a70cb2144c348447f8b8a0f7c1f783f105760e6423f887b09ea14e43d586911e063aaa27ac8e117b223e478180bd01220234476873906dd11fe2e283ef07e20aec1cc86590d0e23844688bd911f225b478180bd0ec60014048808d08fe23b41b7873b09e938ce542872b0ad23ccc54a4cc1998238ca799c8410b622ea2798cda11b063cbe0f58bf29c67) (q (ReplayFast.packedGroup 6 0x27a462589a7084a29d44fa8af315961c9457b88c30fc61efc3de8bdb1e6a2bb40b886110b7e225c42f885b06ae0e6c1ce84ec91872b2c3928af70e562bd436389f7148e2104753835710762abc3898711042a085c24f84a1006a230c79a47eb95e6376c3f54df184b62172461c2d51a911fae1ec884f15e62b2c461879f0fc61fac43d8bdb13ca27a45768c4b134e18442df889710be1a3c199838f1be1230e1f68ae715961c9457b883b0e562bd436383d913ee1c4c3888a47042a085c24f84a114863cd416a80ef11860caa741c0e50b51309632c8c2515f91ce6367877b0e71309632c8acb02f6309475488b11d95309632c8a47108119660578ae50cb2309246ec8dd1ae919665be834f0e56225c5c38b530cb235d44ec893f180e07a4799465996fa0d3c44b8b531d0615a432c4c25815e2b9475c8c249dcb15642be4ed78d86232275cc0af15ca2e6c75c872b170e1e143928ec99e0e2e3a762c1a302ae1a3a75cc0af1d472b943968b989d2315a4314859a9b4b15a43148ba89b073d1c0d4445d83aa11726afc93f05d133c61cc884f1276250c61989df10f635d442e87a50c32186c3b58ed094d71b242b4859b0b2e208406182d314d5326e4698d7498cb0d346784bed91a60ba253bc5691d4125ee2b085a692f3007400f82ec91b335d46af868c8d0f155c2d3445b88b6126a32dc75110ca17d2329c9651341185e1ef887e8c2b148c2a945398a52138228acf4f0be913d624883498ee61bd2057c349015e2b641a78f0309ea3ca45a344f58aea2fb2057c17b0692215c45b87db11761094057834f06a229c451884f515a618442df8d7513a6277461989a71e36145227ac0af02f60d2442b88b7117610942ba834f13e229c419c83510732213c15d84f513ce279449f8c4b12a235d470b885d0c2a14e479b836d0cb60daa29cc575109e0fc41f78e910a7113d61a78f1d06a228c453883390fb613d46ba89dd134e3a4428ac84f10fe0fbc1f887290d1a1a3c473891712f2069c021853e89eb213c43f83ef07e221ec2ba8a3114e2185430b8ad50b7214e44ec89dd1946269c32940af86920e6442788970a2a279c4f2893f1896301c42e81e90dd21d6c0578ad309ea2b6a057cc25069214544f28c4b1aea180c05745158a2a1a1a39ecc8115a9145661283490a2a193c057cc9b0aea213c057897b0aea213c057873c8a2b15d41cc872b109e0aec43f80af1936180c6ba89d9127e301c6c182e8869305ec28a89e7127e0d245bd8ad90e561c943968b7316ea2de4363878511623b921a4c51502f60d2446c4a098df628343ab48d991b22b8c7788b5091b3279c651884f0576309456985bf10823aa475388b115c21c8c3938add15b6282446c8ad71d722b52504c6c710762b5432a85570b4e125c6968ec3090a26a447dc57105aa208223cc6c70f0a1bda1a4cea30a2a0d2471584790aea05ec5048ad711f629dc49cc72315b923ee4f588d713ca25444f3893f109e0aec57088b115a23aa41ef83911a1e0db41b5842d05d2095c090812504ee0a9c05e88fb127129de4f98a730e4e2b6c2e684910d8e336437a826f10ca1e3c76b8052941314544f389eb11ae24fc0bd8ea50b721cb41a78f3b1e820e447624479955a294c75243499d4614540bd86290ad20d2456a8e2b155a2f8456888b115c21c9c79c8ada8693279c71585690c5236942e98575109e0aec1a78ea5069231942d8838f0e561cb42cd859710e611e406684911ace31cc5c145158a2a28245bd8a771d422dec56c8ea50c5215a45d58ec89dcf0b4c76ac6d7104129de56c884f14ee05ea504ca0915c63b545b04b9d9e7a17ea504c84f173a21ec3cf887f07be397c28a817b06d23b9c5668ad111622b8469a87a315be2b7441d86cf1ea23d34393871115b612843bd8a089ea319e4367883b0ad218a441082d505a626a473984dd0cfe3d3e0c885fa9e9b15a431485f519da208426e80a505a626a27a5c72516713d260d38f4791c2246a7a2c2170e353b9e1a7884f173a21fc0bd872d1dcd3d0e1088328995b2c1c5ae8b5b107632b279ec15d0136034a773ced31e812e7632a85151dce2d842d8865502f62b54325884f069e1cb47a08ea105760da42b486291e7a369467685f50b2e166c49d811f09f205744a7836d173a0e3c024887318e62d7a7a0c3df1e753cf62b486291b4a165c2cd8ced0bea02ac0ae809b027e118c27c82e900e601941c784e117ce21ca79dcb5f11622cc2706c2bb1c193b9e7528f1c8a2b14547734a7790fe0f7c59a88b10e5a2de24fec5c31d4923663278ad71de22d1228ac84f02f614544fe887f07be29dc5718ad315a216fc30988b115c2327469a8adf109e21ec3d18add0d9e397c566883b14e221fc1f783f114621e94470891b0b7e0f7c3cf81a715aa155c3ef87110d26125c46c4eab8ef621ca53bc84f14ed38361cb8e0c93fb27f478e4e2989e6231a4fec6851d49145642789fd0a2a397c5668ef11609145628a8ad30b7e3cea4fece2b13f902ce15d8397016527f6183884f02f638a45718a7114e627cc5188ad30b7e3c7443f887b07e20fbc1ef879f15a222c45708d350f4a1e8c56f88e715ba245c36789fd15aa260c65185570aba3b042d44e29909e05ec28a8a7790fe0f7c7788b51165e22c43968b4e93fb0aec4a989a50d1e069c0a28397028e) (ReplayFast.packedGroup 6 0x22bc3c2886a90eb2cdc5868f33157d1f862da8b308f4f0f7c1f683d90fc227f43d341d5916a07543ca47e18e561f820eac1bb03a91fae157844c8fc33a942da8b59115e1e1443646a38ab217721cbc3df07b2024c0bd872b072e2d445438a05165e2d243c28ef1115e21d46e382af089a1a8c3fe43978e560f7c1f683d9012605ec1b483970fc22c5459f88b50fd62b1c0de835d089e09a41ea8635019a1ac43558ecb0232152407686808fd71cac5c28aa70f4703e43d147e1915e18cc79c8f2910d631343c28b36872f0f7c1f683d9072e1e9c31980fa8f4f2c5459f8ac7116a3cca1cbc72b1d4a16f41cb47a3807214f23b5c2af0ff114f62a88c28872f2d84457863310ea1e145ac42518c6621ba0eac44d0fe21ac207dc8af10dd024e0bd80fb17b62b8412887a303aa28c45388399109e0aec049853d13b2274c49f894f18660dac1b687a710fa31a40bf87a117b22444496845705da0e5c05881290bab197c56a453d946227c45388399109e0aec6ba885d0736175430c861b119e238c4638915124614f449f8ad50cd2199c5ec87a713ca25441b68a2b025115ee174857b108114f6427895313ce0db43d38c6902fe2f62049c1d513e229c41cc884f057621fc4f389e51946312c4a88d7507360db430386190c36233c48a809315aa12662da8f1088af0734129823083ab2b4c4f88a710732213c15d868303aa21fc325845713a6253c1b6811f15aa197c61d8ad688af28c44f88a710732213c42e85d50ece327456b41d587320aec4f389e5127e312c4a88d7510ba0e6c1b5836d0ed21d9c0a688cf11c638cc47c89230bae23b40ea81f505ce0bb41a88f5084a312643d1887907da0fbc1f88ae1146227c4538884f05761a0c4f9835115aa199c32f88d115ae25c43f58ad30b6a155c7ad89d91306328c476872304a2157469c8ec108ae126c2d542519eb6274c4a789db130a276449f83ef07e223444be8ebb12220e6442782bb0c32186c7ac853d0ed61f8412b825105da3c641b747eb95c21fac7814c9d8fd62b6a4f9cf6313e529ae2e18c9c93e70e6415d8ad31ec22b4c51889f114e20e6442786831aea21741cd87690ece3b4456d860d1ec9126624c87a38b6221041a885cf155912661f68acd15c2213c7af8351093227cc4ec89d3194630cc43d8d350f3e1e8c56f8add0d9e20ec5354cf18b6a2b52535c71115aa125c2da868693e728c453889f119e20fb41f88399109e0aec6ba885d07363d6c30c861b0ece1e9446388e310f6240449189e715aa328c2ab8e8311da0bb441fc1cf03e91266570884f15a612644e98c3310f634d43cf87a315be2b7478189f314e6376c78386350c621dfc029449995a62b847af8351155a0ccc1cc884f1aea21741cd875b0ece1d7c56d8adf14d62b547b3884f10f6279c6518a3113e229c47ab883f09323c1c56e4f6795a63d963f58ad694d717fc1f68acd07b228c44f88a7106d21e8c3d28add1eae20ec5358ad69ebf3d7c5698f6395aa16d44204f5f87320aec7af8f6193b224fc17387230e4e07a456e8ed915b53d7e1cc884f057621743ad87670ebe2b6c56f86c90fba21ec4f3893f05ce3d3e0f486f69da338cc3318ed097b705ec5ed8f4e8bab19943318399109e0aec6ba839b0baa182c306836d118e25545ec89eb0f4d3d3e7a78f5d8b623a927a7c0fb0e5a3d3a741c557016215ec7414f5b909e35d41cd8f598c3618647684f578c1618347684f5593a625942ed4f5392aa277a7a8c125024202f27a7cb5f1e9e2d3c2da8ea49e9f1cac5c18f4f109e24ec4a18c3313be21ec6ba879f0bfe1c946ed8b8a9e9f0d3c1cc872b17060aec60382e903d202ac248859d10361be27a6c8d511dd3d1e35b88ec9e87155c5694f2b84e20f32510ca2117b13b2e2b4861f0b35288677d88e48e7318e443740fb909e05ec3418a2115c62b847658ad11d520f7c07d887d0f3e1e843d18adf15ba1c9c39c8ada81f70e4415d89e713ca27ac49f895111ae343c174872710820dac1b6842f039a094c0a4817301f607d40d4891d12453b2e5108ae302f622cc5708ecb15aa27cc5398ae30cbe2b5c6688f038e4e2b6a765cae102f63b2c56a496f92de18e47954ecb916627cc539884f05760da47658ad30aae16d43938adb1e062b7c69a8edb13ce2b744c18ca30d8e3c442d38c2f193a036424b83331d4e2ab469681bd0b9e3b0c08c84751e8302ac2c04ecb916627cc53986331dba28f456b8adf0abe34d476d89e715ba23b435b8ecb15b51e9e42783ef0f4e21f2628c78f18a13cee55b8f33837a0d742254f299e663ca279cc0250052281431985a09e67020c04385e30d613cae4b78f01078a371a794c083010e1aba78ec02f005616aa78dc6bd132928860bd872d14412fce022897c8bc317842ed8125024218145f9439785760e5c7954f03984e3bc61e389ec9d973c1c3c78c3910dd376e2488ba90d8e3364761881703ae1c4a510cb971546288475287250e5616c45c58b8313ee2b146ed8eb9969e16d45af4ddb8c66124478385a10f1e1e440668052984b18142be4bdb8e5a2f6c56285cf0e562e0c7528b5f0cbe16d45b687eb169d2f6e75289f78b7a2d7a461c5c90fd7187c2b48ba88fc70b4c7a1439b873619663b5885c89db11d46df417b984a215c32c8aff15e605ec45d88b71bb61fac427887f13ca))) (q (ReplayFast.packedGroup 6 0xe7e1cf81f305dd3e1e2ff8cf281bb03743308f109f0b157c32f85a89f0715243f94f81909a197c43f4f7f914622727bec55f0c9a16a2508c82f14213dee39589a89ef3155c2d54f778bea3dd629987509ee71f2c33a88a082f305dc0bc887e9ee30a5c10d4f6f8532086a7b6c85d1ed7312c4af4283908a217a13cc8ab080a226a0e8c28304f1072e0e881cb05cd09e613c842c9a1b066c6864f69908a3c6a7b3c607108e217a7b2c5590c0e15fa6a5c39f1a953d8e208838484af0e7c173825708593d863da88be9ebf090c1c64f2f924207d2786c29b0841286612184110719285610f83f5874610b21d0c1ef1e5d00a61d08f0c804f03fc4848314801b2fb442e400b8f56239a004c00d001600244d4872b142a00a401387251431060e41883f50626060c43f4f5d811a049a32cc3a70cb11bae477881311aa250c2c086eb05d53d6e2b4859e9eb316d46174f578c32216a7a8c339112d15de2ac85769e77205c44c495781c616a21d5c8cf12ae0eaa50cccd914313ce6339889c8aef02dc2bb4f3387660e12794c3ad07093c6614782b282a310c40a8842c9df3229444c44eb89d213ac69c415982b210bc0a9814f1a6105660ac81551a61384640c83ff115a19b444e45e9916621ba1f9c3f31c2217a277bc2430ea53bc61f183109a8b213c6a246e39896216c61a89950dc615f276dc84319e53b460cb819107113b363388bfe8d77206440e87110e2e1efc10c46b98d721aec4604ec1906a2faa741c4b90c2a12f2738c8e513a538d629585fa9c5f062c0e14ddb86ae30ba6dbc77f0efa014a6c7c04f009a1e6a235c46b0a46129265ac3c90796014a64ec86d10d61bdc0b68cb499130eec1de8c88929b25344094c899b92014c283886a98af154425d4c2988c212925fcc2650715297e40c8387071a098c1eb4a2b870e098c1c64a0598ce0e2c1498e1a94030f8c15c8d8f1c8d203e40782e693fb062c0df49f386b6294a4bcc40f0709254e4248377164121d65498011001e27223f0c6cf1ded1ebe1d3876f10b915ee35d82bd132915de1cc86070a7b0ba461b857e8a270d7c64c43f186260a0c18a40ad815a0afc17443978b3616740b68c5683ab3a245fc4103903a39c2011cf5d0045009600880130065008e3958023012605ec1b4839710ae040c1e788b507da0f64586802512a627ba012c02306d20e5c42b8103079e29ac012402383aa0e5c0818023069e024c0bd836910ae0f3c45a884f0aa227cc4e98c33108216d455c81bd0d621abc0b6864b07aa21ec3c48ecc80470d3c0ea839702060fb41ec809302f60da442b83cf116a3ca41cc82bb0aa227cc4ec893f180e0ba40f480ab00462c1455b835d037a113c358826902da0f52011c53d0922008c2d086fd0c6a1e520eaca6b03a90fbe33187ae83ab0da41cb885702060f3c049817b116a3ca407c8039069a14f471741039eba040c1ef83ed07b2024c0bd81d514d61cac59b88b510e9075608189fd069e0f7c0ea87e1108107561a7839707320fbc1f683f107b2024c42782bb02f627cc4ec89d3127e25946198979180e0ba4420857b0aee23b435981e9116a3ca42a886f71b6e07543ca81670c4a112c357864b10f628041ae8a3914f2144c5844a01945a29b42898aba93e705ec04988b51e5215441cc884f1aea21742ff875b0d6206f401c89f293fb29ac081cf5d020527be3958abe8f471ecc3894103872e0f7c1ec809302f627bc1a78e6714022a0c597872b166e1e8c55a853d0922040c2ff86351aea1e544ec86fd127e07a4603410389222ea42d08817103e0434081832a8f470f7c3958b37165e2a0c3d149ef812605ec45a83df07da0f644f780250e5621d2012c17b01260e5c1f683d91c6a00944fe85ff13b235d24fec34d127e07c442089f98b7a2d62012c551116a3ca41cc884f0d4e1ac432581bb036a009449d89431866277c43d885d0f3e1d6c3f940258c9600941a680f90732213c15d81f105d2297c0558ecb0b42166c241881b0aaa15b43408e51136e14cc29589e31cea2dfc76d8b8093df024c0bd88b507da0f644f789f913f9009601280290b4127f679d8b0493f3154445a8f290a7a008c01c89f9037a1ff435882af0c6a18c402949ef82f6024c45a8f2901f200e44f7853d140927be0bd8093116a3ca407c8039072e0e6442789ef1286277c6ba885d0bfe1d6c4f9c8b51e52154425d86b10ffa1fcc4f98531036a0ab4157801103fd27be0bd8093116a3ca407c8039069a0e5c1cc82bb180e25e417481e903d602b44f749f9916a3ca43ca863503a927be45a8f2907e20f6442785510a7a12ec5428a4513e61d6c3b9879503aa27bc42e8b4d0c4a06ec2ff89d913a62d1435788ed12ca30cc32586c30bb621ec28c8ef893e737443fe87f30dee0ab429886c90fb127be5228a85116a3ca41ec884f0eb61dcc3ca81d510ba2d3431281bb13a62d143578c330aca192c462887b0f563aea4c2c44119110e5e7ae839690f3124c37a47a78cc621ea1cbc09302f60e5c1ef83ed07b20da43d38a6b10f22c5459f8ac7116a254e0de835d089e09a41ea816d0aa21ac243cca6b0e560f7c1f68879115e3ca459b8a15157e0f144a981bd1b8e153c3584879915e3ca453583df07da0da43c288790c6e05b44a983cd04da37447a549539872008c01289f913de06f41ae811c90f3) (q (ReplayFast.packedGroup 6 0x35ce30d885e9a87350c2e79002862f0cfc18b4d4f86563afc1934ccd907233326a0c56f1041317e6508c3318bd2ff62b88bfc9a7b07ec1814d2993ce27944c18c4b0afa32f642d8475197933e6424839310b9339e06a830298531e846a24beb87c62faa54fc4dd0be92a6e2328820808f011c6a749bd860202646de49b98ab23b822f1c8b1192111b623684a488cf030408a446184b210b21c1c8a510dd0b7e54584610b6217345458d2914dd011e3638a9b0d92011c5538087010a019c03487231546339c3c28ffe808f021c040806905be17fc5458467185226f45438cf90d96129402389d9130626e469c404799f21b34365807705be178c1c1804b00d21b246b48a7f153e21140238857185226f432485ff010e02146b6885b18a62a8c3ad8a8319ff22d43fe4cf99a7a30a63638d4e937b01a454d871f152e1b2c25280870102124425b4869827a0e2a233c383151616e42da8d9285bf0b7c42b8467150e26f454b871f0e4e2a6c55190011b11119e16f84670d8e30a2233c2df0aea012c233886893332a1c377cf5915150b7e377881b00ce0194034804b0b62353c36386c90d961b3454d84e100ee209c2fa8999151633e453782df150e030c67f42df94de157c36586cd00ee1b2454f88450d8e2a6c41382df19ff21040418081066604540758d7314f50b7e30386b300ce019403480ab01823d944208f3512fe3fb416f88e499f333fc6a786c71536209c65946ef90ae01940348d4120061bbc54b9005200233e434d867ea00b350469e86ef810e021403380690d8e1b2454d87d90e462a8c37787f6a00711845454d89810e0214040871f0fee12ec3828a9a9a83362442b900115363504377c08701021b2c3778e6b096d4006024804b0d9e1b1c3cd4bf397e614fa6c4cd89152e1c9c8008aa29b131b1c54d8d892003021c04287f7111a1ff26cbc75f1b2d3ffe3ec87f69ffb3dac21744958c2235b2233c46709293fee09e85fa9a0b02140418d049acf26544a38bea88c311842da8a871ace29ca08dc11d0236026407b4ff78eb61fda38cc8150e31362e41d882088c3362c41480870102012c25d84bd08c2125442080830102019c0328069066633fc7fb4d8b9052021c0418081137a12ec25e8a87092e11d42ab8ffb131630d42c0884101560ccc67f8d8a9ff7155c4148083010216ac06c88410666046c67f8a6e9853021c040806918513fe6067859a9fef29bc08e80cf1ad735ac79a4c29897630a425e4ff58efa12243a8853108e53fce1fc8ff102ba2f8a7f8c35905fd3fbe1dc82cb07093e3e41b8f8e9fdb217c4ec898311da15fc17088409fd7235c2164f71865a3dc41954d37905a34da7f4c01701a93f9e12287569fbf0c0417e81691fbd3f9616582fd1fc70ed41db80529fc30b34366830105fa1bdc37c81690a0e3f7e1388052982b1b5c3a0826f182a324a7eec2d705b227327edc8150ea50e7642d885f0ed20e7446d4fd990320e1c1c6816d04c6014a681c5b71a053f5e36686fa8acf14240b680528acb15942b34fd585963efa7e9c15b02813f467e786391b8e31cc1dd886c9f9f21bc43583bd18e53f365f383cb10dd3f2e2a885c90d4d3f2624f87169f8f102444e4fc5914e1f44203889a9f8729ec008800f00262732616c72d15991a263448c2d10bd1a264ef88d70d113f0643e8c6902f209f45ec4fbf819e0bfa7dec551116a1ac27ddc04513661dc27dcc6e5101d38d62b48e3519d925d6264897512293ede0518e50938329bc0088013001e27027d0c2b9066a0c427ccc53b0c1e3e620d1c1a30c261a3a644c81f102e0ca4196819301e111ae25e846b097125ee0b480d288a7114c4bd4009801232220eac00903a932d60048cb4804b00240124c51801231426dbc0091b6d3c060048f00947b002451e4c9d801232721cbc009072d1076004841c9e0b0024782472180121c82784c0091e113b760048edc9cef002473b4e9980123a62036c00900d939d60048e74946f002451b406b801201aa019c00900650b6e00482da80df00240374035801200d201bc009006d290e0048a429b9300246e4479580121e526e3c0091b8d324e0048c929c3f002470f4dbd801236f2675c00919d533760048cdc98e700246394c4d80123132668c00919a127b600489ec9873002461c4cd78012335a609c00918252fbe0048bee80a700240294c05801230125f3c00917cd30460048c109f3f05b40b083888d77002435d8035006e206440e87171f411aee35d87851f3d3ed6426865f10f53ece2e680d29f63173408b46bb8d763e7e7cf801a939313e426f46bb9f621aea4e1c15f027d1aee0048077189a273c4e4803713ae2f844e182c91f661aec7d0cfa1136d3ece004881d0f0a3ecc6e4863d03fa2fba7d9c009103e21cc65a82f30926167a7d8c6331f5f22bc4354fad84c2091a7cfc81d1032002401a80370e463e7a7d3c82b068621027cecfa71f393eae3c6886c9f53058c2264fa7935222c41e1886d0f0a3e9639589b69f47059c0e04fa18e3e26fa7cfc717137d3e7600d872d13513e6e36788370e3525be004896e9f3319543464f97914a21aa686c551096d146e2d5851b0b5103f62d48d0d01f925be459896e9f2b037c07e4f938e4e006a64dcc9b180d3e4636787c91ded3e3e3e2889a9f1b228c44d4f8b831a03c27c4c18d0281) (ReplayFast.packedGroup 6 0x11c6394c4d808e3132668c04719a127b602389ec9873011c61c4cd7808e335a609c0471825164e023859297a3011c5e84bef808e2fba1bfc04706fd014e0238052980b011c6024be7808e2f9a608c04718210eae12e83aaa1171ef4844c4a10c85421e0238067001e004c00880370c8542163dd88371ffe1c442508068a1071dd43aa5081808e18ac313805283ab033c0ea507f84de0c0a83ec89b17d60cc283dc0471b921e6283cc815102e410a7f1c0471fc507560238fbf0602075483bc26d02da0f4a7b5c27104de0c12762cf6b19f13386065835f19c123d647a891897e71a347628bf2a0eb18446cd50738da21b4c4d45071808e2f9c3a9506f808e0ef41dd837500a6304c26a85f898ef011c0098c76a0db011c65a87851bb1365e023883b065a1c5c6cb8712a0d716c439190699672419e5ad8c2f20cb0d4c56e506382c23c22830cb0f20bf1c8c5894e23832e388a82ec819103a1c5c6dd905b8532086282cc5c90b35415e02386310c6a014a82ac6270bf5414e1f188828d43202c40486550d4141468278b9b108e2dc2827c843109a2dba826cb9710862e62825c7570ea20a5412350498e462c924cfc0470022003c009899ea08f1d443aa86d7208b0a4c1234fcd808e3f344355043808e12445d486f50df2299c284826f00a54106294846909bd40fe00c84d9049140f602384d500a6189409785f6a077005c07850398fa22282784c18d1e1140de0b181bea06b04d41c55033851a1fda818c34515cd24963968aca923f249448f502f882e105479a502d837a1aba815caed1eb22bba61fcba5187d3d763928aca8bbf177c2ed817f1eb940a633890278f822262812c409080e3cd2811c2af08a140864c18d38a03f064c0544039808e00e280ec9e5041d03a6074806a9ac3210c6cc88311ac1406e12f82b0a02f085c3894ff584da0e1260ac04709ba135409a813d00a630540364fe799f23eb6654861687a330cc4b2887f10f6176c143851907a13e6e1608f509f172ba41608ae69f0b13ec2704f818aae3d46738885a9e93064c20c4f378bfa17d40b0813e9e4b01343244f09814204fa778c047001e0092776ce05168e181c5b24e8f8a4213dc2a94e738a0a1922731c16907ad397e20a8dda9c031f2c44c4ddb8f9a226a486c29b0fa503f615c855701be02dc2db83371d82251c4a58c35121a25dc2bf85ff01f9272e02380110026003c4e54d9783260dfa5f5c29900cf011c03345e190aa17824b3c80d12cd008e16e8022812721dc04940af85ba02ba265c6d50995280619e8bea8e3320c45004715808e057402946438e321c5231fc63f009e190a2f0c5590bc12f6e43b8bda9afb21146cb409385ba024a6a5c8491e6d02be43b80ae9a87213c73144cb89963fd262fc82f18bd2fae4178bea8aef0aec2bb4a01866a280269bc07b1e912a6650b8a98955720bc5554617909e185a68bc8311de120ae4158f5081bb16dc06e4d09868e352a43cc78710f10e6e424839a982f16f46ed445988b23a3a553c8511dd92a8e2998e72952f212480b4a938f5234da543c5b51a612a0e4178f8094f720bc7c243ef909a0fba24cc829093129ce4278e5e94df1b5c7f349798f8a3e6a22ec2d112f1095612a845c93330a44792498983b23eb2377c475096513b625c85230979119e0238011001e004c4df4115808e00440078013139d021e6638082810b02847c54083808e003c00980111485020606180a880d3011c60b406780223c22032c1ff0df5012e41c8820808f350c5498989008d01261d9886e808f29cc0258aa71a862a4c08a875b008e2a1c2df806900ce01940248f35069e3422023cd17152e011c645404b9506012c3968aa280ef20940bd404b810e021437788b10ff901264cc8a7300920d4c54140499a2e2a5c02581fb0091012e0408d17152e01dc2428d17152e011c02586f481032664539835714de0d0c53d83330106020407584668097012468b8a970de635f2024c99914e60d0c53d82c90666345c54b80470092012c17e86f707861bbc27687989b3f0d6420283289aff0fb474f4d7d9a2e2a5c02386f50dde35fa6b5c6111b7d35761038e9e9a3700540fd8dbc9a0b0cd46ae4cfb85ae2082620cbe11e692aae32a8d3489db345c54b875b0ef613b2545c83905a2103c1944a7f802a034a377cd17152e1d6c3c284ed822a2a9a16fc825112d04566bf8a8b1052350c54982df150e16cc2ab86ef1ad618440438083010213b455588ab1a0a29fc424885b13b2260c6518dbf0afe310423a80ab066633ec08a8a6e89db350c54982df150e2a2c2d98611010e02046cc8e0113b2125c4c184ed096d31066a18a930b7e02140418897187e209453d8aab06b235f42028c4115451bbe16f8a870dde346c5414d6b9ad6266208ac1151b3e12da6b5c06900ce01946b5499985be266280cc8490732003280bc39910b9405641b8820a027078410c50118b723df2807c1d9040140361dc8872a01717342cd5009848a1d4a803c0cf060534761ed8d1c9a0b0eb4682427b885e10cc13d82a6a00b1ed445583ff1135400e4538c90a0030ae418a4fff906e32ea7f6cd6310f93afe3088d989c0320bc32a85570c22169c7008d98942316cc5084d938eea21aa6a1cd43150e17248014d8990fe06042d447dd904a210c4bf89831866276443d87dd1b31))))) (q (q (q (ReplayFast.packedGroup 6 0x1f243e38ef0a1cb1fec3f9826b0561209e49088de804b439420b88271052208c5ad8ad5004a2d843968b5f0f763e32012d0e5082e20a44138b5b104600945988c43032a438c87bc7bb1156227a871c829216142be26e904a804b20a4872841715aa009455c87ff215e438c32581910ce619dc5298b5716aa0694301868f1346312c629885f163a0e3c63350af9052209c5ad87bb215d438e872841721c53fae7f589dea1eb15243fd50e5904e20a45ad90e5082a20a44118ad50e5a2d7c3dd90f493af004c007801113ad386610b80670f9e3862872c2c910464394198882710522d6c10b80670f9e2b5487ac72b010e1b1c5ac50f38e5a2b722adcc5306da17fc2ad50f1989630c2877c7cb11414396413882910462d6c873909916b21b1c86fc713042e021a86dc26705650096164882306b6436486d90dd21be03b487390e9004a439403782150da6128438d50ed8b96415c2cd50eb83f60c02872d0df01da436c41182c906b6436486e90e9004a128c87250e9842e105419450e5a1ba436486f80ed21ca439e3e787d11de1439686e88231b75438e41188a0a1c322fc44c50dfa1b2208c86e835b05920cb486d8215006a0cac20b90d700d14376413882916b5436e413882916b6208c1ad82c901d60cb419590d9082e01a420a87cf21b6206c04350db81820d6c00a82c9131a28ba86cc82510522d8a86bc4a30f9e36ea86ac40f114140f6337903ca1a70b3c16689c69a9b155c4178d4c80171eb40054fc186ba316a6bdc409113510ae06582fe884f16e442186111f82217c7ac8655084e10ac6bd8c809f831844421865513a6277461989a71eb23204214868e9c530f041df8052843f087c2fb491f8ad233b410fc5f5026a135402941d18746074421682e704ae087c016891f03e909661d1884312c227644f383f5085e391c67982591f82054c71450d190361d64867ca1d133143362168c7998f20b9a70ec3bb1c390e0e3198382a197432c55a833f1561432e1aa8345160527f635889fd0d4d2c7e4298851163d432667589ad218321b4435863b196933be131824a997721bc43589ad8f1632d2230c1fb0df501de8608b5f19762d8c412856916aa118458e88550ada15ac4eb8817103633bc4209097135a16c45ad871319861e7c3de801100ee274c6198d4510f62cc43258a77116a15440da86ae80ef3e2484b8b5b103615ac03b8b6108c22c742b689d71e0e12443ad86f9152e07ec5774cef903e206c19990b5160e33bc84b89ad1b2e2d6a677d0b5160e0ccc2b6856b13ae207c40b8ceea18f024c5774cbb997642c2677c32906562b541a7835715de2ae40678ceea16b0d0c56a4f399156205c85a87c30f8200442048f38a18b00e425a50c3915242c2860c72d15a942fe84b8b5a9977205c40d9097135a32ec5ad50bd96be42ee3918b5aa1731c8c5af50b78482004285ac8171e76226c0cb8671080e0042859c48d0b41427e40f81f707920c0a03bcf8908c22c742b6856b13ae427c0fc81fb1b9242cc43590b516be348c457807716c542d685987231e0e2d6a859c78521632b54857c72d16bd42ae3e8889a9cf742ac1e483cb1cf542ae40f83032156162c6288872a15b0e2c0c78140a157207c0688302a1530ec41d78052a14f206c37d84930b12429643990a3877a0eec02950a1877a314284fc81b179542762618bfa9cf7206c0298c511cf5426e1dd8dc89aab0bf46aa83029fa322bc7e8446188c23e2284cc72b15a9118684b8b5b103626b42b584610ada275c40f84911e0e1be40ec8385071a2b540af872d0f2a2d7a4d6c56d0ad6275c40d81d715aa1cac84e446187b211846eb8b07212e2d6c2b6856b13ae15a45aa881f102e206c38987170f3e0dfc1fe8413031e2cc45b1884d10fa279c4f2893f135a42640f3822d048a08e45ae909b213b2f2c5ac509b8aaa1adc476873f05721d6c3b08aef16c23724806509983d207641c5838f1a0a2bbc0fd8f8995aa32663958b5888c3425c5ad856d0ad6275c40b881b042a34b43898dcb0ada15ac4eb909716b634b440d8215102e1c4c29884610ad2207c4f18c9916c62094420909903b20e141c6815f1f1142662d8881f1036079c73c824504723bc43ea8195030e03b4529855120ae1aa284bc72515a932662b6856b13ae207c40b881b13c6085469687130f762f445af818d0e4e0e345ac81d91795118664c8b07067211845774c9999322bbc1a78ad4a12b0fe41944c99866615b42b589d7103e205c64c832907f23f52849c35315a9326619981d719323f5656a835316611186199833f068a2cc455c83ad1fa90cee12e846084130cec16182091a2d42461c090449863174c52d8c30a11f030c805508da11a2b6c3928b7ea11b1c7c3958adc8acf2e143958ae2808f011c2b34fd9808e3f627efc0471fbd3f960238fe49fa3011c7e84fcf808e3f3a7f0c0471fc125be023896e8013011c0044cb5808e32d2012c047004931460238c509b6f011c6db4f01808e3c0251ec047147932760238c9c872f011c1cb441d808e1072782c0471e091c8602387209dbb011c76e4e77808e39da74cc0471d3139d60238e748023011c008400f808e003a009c047002537260238dc88f2b011c3ca4dcb808e372a6e3c0471b8d324e0238c929c3f011c70f4da7808e369a675c04719d533760238cdc98e7) (q (ReplayFast.packedGroup 6 0x195458e523795fe0d2c5a04f179e2e2cf291ac26907a948ce1b7923186d605f409451c5a38a2d0c2de8ab684630dbc1b6827f046148264249208a45f4864029522d87462c62915c7b5113d48a64c089f49c27057c7095227869621027d4c1691f5131266248a90a44b36a49078675113d488e04c8032a4430d94517521f8ea20a543ab4ab186720d44558521d864201b23ebc0710fad486e5948d7515f548663e682370ea5485e09c806aa21b0b548864bf3906e2fca90ac8a1241e17d2909cb0d0e3a2c4a908c71d1679483e2968da8a41b2c641f18b00a41706d47de520987320dba190c6d7216e1d4a10ec2cd03ee079c18083210439481e0978139240e014a8ffc5f523fe17ea7d2c00f1f4a31da903cf1300d53e2e8ab83029b5f36bc7c55205903e205c198832906b63eda901c32b065200cc1088ef0a403447474891ff8322455a8fec1bd1f7947ee10b8330a3f32cac1f68b14a3ef2c8c1ef8b36a3eb2cac1ef8b3ea3e71ea46a251f1964e0f7c59d51ef855a1fe28f6c00f027d47ae0398da8a3d346f442f8d9b1b71479e586833915e947961688d8aa3c708f43ab51b9832e46e289cc06d08412a4e5499138a3670b2c8d94381870217f28f0c1931de1477e588875f1625431e8638b62a36f15bc8db49bf937e477639289a8a3b720e434b51b7802e13748db51d995ca2bfc6328ac8a3af05ec59651d58c4a014a8e9cd7515f635b457c51d186060bf41ad80d4a39f0d7c17e51cd82d605b4181442380e6108a8e5c2cd148547266b68b26a2970b248a551c796362d4c0498aeca38b170c2da8ab899a3229c668519386b6464a8c7c2c9231d470e16a80a8a3830e641c98aeaa37f2e343928ae2a37b2c8c6298b36904b0a6c412442380ea108a8ddc2d305aa01ba514ca2916f546e6039818f1b5217f28bdc2af22f546de2fe91b582c2063c09f51b39fc60c0a71ec5711c7a003a8d8c18f00d615c42fb51af90e60eec1de848f00a546b65fe91950be946ae007852b1ff715c47fd41cb839607428d4ce291aaf0b3c6ab510f8576443a8d3c7d5010546965958b9b01262bf28d1cb2b17362b8c57e802517b546867148302a18f431c58e519f85760e441b6519d96a2466e7ac8b60a3330d2c7ac411d822e0c6c08e519780ea10628cacda908c601ba8c9c2c90601464658b833915fd463e1ac8a2ea31b3cd48c5c9c123130d44420c0251081461e594901915f5461610183cf04e5460e10182729773003c00d4ba5974a2ee28c0c2c9199145fe33a85f522fb15bc2b8806ea2f722c43fc5179a2f2213c4258b26a2f32cb44298b94a2af026c8ab51779cde2cac4298b92a2eb15bc2b8806ca2e7318c42e5171809e01441e9516f966e0e8c57a516d832e063c676475d98c61d745c2516b847e079a8b4c411082600423aecb930eba2e5a8b1d13522c5459e14d82930ea545965728725171d458e8a28b9aa2c320b44188b0ea2bf22d43fc49ed93da2d4a8aec197031e17e28adc417082a00428acc0af1d69455e0ae813e992f0aec64b5155906e1c6c0f08820a2a720840f38839043945465708b3d16be16d41a98c2ea29f2d3c2ab8b5ea29b1cb457150e190721014870514b9c5245261ac82fc8b8317045a451478cea17e28a2c84310962e4a8a1c35f1f7d45067548f58a27f2d845bd8afd227b2f8459f513b97362d8432a8b7aa26344c45ac513996ea19545ad513797322d7c32a8b789b5736ac5c086bd16fd44d6421884517293c8e7918b7ca26721cc43583b3117944c632a8b728b8318445b945b78b8216dc55b85bb168d16de2d985b7157917065ab8b430b822ae263fc83718fd44be1de8052a25b04d40b4838aa257014c26a8e74a2530b2c3a987771c3e40d67f19034a24f064c0c6838ca24b063405080f6a05b2e343038b68953f22d481649ed8b6a2d8a1f5c56f153d0fa61f483eb17b11ce6459873913d9225e0128896a2030044880512389fe141435851218802113a88fcc13078a18bc311895b07f204ec224844d06ba07027d5c3c91f5544762b48e351b5217ea88cd0d3060532ce0128cb30b2d438e31485691e0a21ac3bd8c5102be05a471a85fb1b52167a86ec7f90512406a86cc0531c5210aa864c5b5160d332e2a88cca9d8f15443564dd78abe19342dc85a6993317248894bf38f8a2282414c821059a0b3c01b4823903a0c02401c1211d8d00960128dd689cb228c86440259052201440188230ffe009486c90dd15de281c5448ad5069e438c3ed87bb2232192c13c8b311932447444d88a311522d845ab83a3223e2d643898711042e14bc4eb867716aa180c67989d913a6277449f8965134e342417485db22421a34272850f17e544862d88b9f00ee410a88fc829213144763dd8415082e275c88dc52f0e2132664148ad51932437288cd0dd10522b5488c8c998d8e326288cd0d921ba438c3dd88231142105420b8086a22f1b1c0435115882e19cc45051138d8e410a888c19105a20e3471182630491443e1cc8a971ea73d4c1b6510d85a601aa1e3cc2b10de0f1c6284f8d8f863e32885c415082e004a884c59d14ce034a883c69b0d32165a77cc6711df142263e79088a20b0e8c217510387f20e1a412c28d0ff100964128829004a2d8a880c00f0026271a87fc533032e0a6c00850fd880601a41648359080243ee778832ca1f3) (ReplayFast.packedGroup 6 0x26da957c5e7255d4e267ad8a2f060207dc84050d5907243529c3cbff10724e1603980750f82106444f4d27a3da004c6935269a5561382921c415113541d620b89ca8b8345dc8f492430b8249a43b08cf9165e41d459a538388223a640364e5f9072397a9c0c5690bee455c2cf4c6d825231b4153537fa6fe304c69152858daa1374942537f809a1ed440a907104c63492960c04d25814df640c82fea6f7102433b889e944b15bc5125091912242442fe5379819a4d9a9bbc17503514dd60248edca6e718a42b4886f10d60ee465a850709fa4dc68ff8f5aa6df2f9c3178c11982221ba9b6caf30b8a2aba9b5c13d00dd3ac64278eb0a6d317342cb53678ad2402a9b2cb3906962bda716c1351c5a40d29b1c8b31a554d8626684d109494d7e2a984b4a6bb287448f5357a6ae2dd29adc71d16f14d6612281e6a6af16e45ad535582c6059417f53538e3a2d7a6d3cda710d53fe62e68ff8a6a31ddc992534f9c3e4caa9a6c2d707154d2e292850a9e17065c785534985260e1a9a3c2bb11c934ce2fa8d330bf14d1611a8384a68718a46758d9310d631cc6d3815f223a3d6a34ec69d037a43129a0c78d078a21c243ac01310e93a7670f87b91d394cfe85483fb08994cf62b485969bd3212c6f4533b87220d2c2165339963a0aec577533796420aec579533580fe01ec34a533395d2185c575533185a20fe4997d0a926214cb603784e0a6571b5c95b932b002142be00c86d5215d4cae3dc8320a6530ce457953278daa137450e532589aa29ba95ec4d502d6014a80fc2d9257a407c0075323a06a13543ab5035859640d4029511f98260abc88f5321847a304a98fc13b14564b5274cc6d705ae3a6298ec2d925794c6e10d8326923f420448f531985963f8c98853178eee13542a6848d0c4e142a98ac07b00fa10c263bc00f18ed44be9888e1d225d4c4e65a88729893312454285bf15214c461c38385026a4c32512c6d514494c3e71482c907f23fcc1c2930d847a014a985c6210a154c26609821e9ae70ea46b952b38ad21724959500f84c2403a983c8b5260b06f46655303915e21c2980c18502b606fa97fcf5b0b9a3cf297ec61f1f954bee87e832aa5f30d4c1aa8aaca5ef03247ad52f5a5ea07f46098eaaa5eb09b43bd86c903f632d426a904aa5cf0ccc9738e86a5e701cc3378daca5e30d4c59d4faf8f0a188c7d752ef8c36186446d52ed8bfa05846db4bc98b9a2f22975c0eb00654ba62d88b9f1792294a973c0cb0609477e8ef834315c21d7c56f4bc98ad22f22972c1610bf90df649e8c4b152e301c3ad837ca5c72bb419c8b049b0f15c46c352c18ad2034496052e187320aec1b552df869e0d5c55752dd8ad2187c91f52db959e0d0c58052d9a152440a96bc3af04ca0e12881c2d122054b568408ceca55b104c208800f25594b4e09a83d6a35746ac5fe52ad8822104c969517fa55a45fa969c4670e4a31da813c675204d4b463e087f8a59f0eec60952cd881a102c00852cb85ae0e3414e92c982760042434c2d910d14b1e80681fd18254b167f18386a5870d3c572487d995621f2960d0810b3d4afe2b785f70bea04d42688052a57b04f45fe8a2b070e17f484091d502da13ec32452bb8ad242042cf8fb30b2d2f765ee806ea54b283495281fea5730d7c86c4fdd85a23f7277bc7b91ded37de8b38df6a3ab18848ea4ff59fea07fa95bc4db0f6e1d4295ac3fb25194ace30f8596a5632b8c1ab8ac6a5530b2c2b48015027a2ff406492a90c4e07f48d952af94564202956c4d700dd4aae26b80129e4b014479252a98bfa13ec7f192a798ce0e2c1498248a54b09b41c452a38d961b3401952a18ade004c09d85fc9ccf399c78f47eb8fd6014a94fc81f0bd628aa94ec761166d4a6e1318756a53342a41c44bd387762f4a94bc5330fa94a56335866f00254a4e1658820a5232c2c3088b04a4d349a45bb528f870a0a24224528d855a11327c5c9c31f154a2e1b3832aa15720dc8554f4590763d128f8d1f110f5400606f9000a513149429987f8a50f2cec6528b10a50b15bc28a8f77243e004a3a7c81d0be21d3a6f3c2d71bcd4a0e2fd928186f61d5a937c2d724dd49fe396801aa4fb2b743d48adea3df1f0c45591eea4f717d42fb84f9026a014a93ccb1107c62cea93bc033006a0ccc19c8327139949d629785330e3549ce16b86d322d6084c00851a790320b5c036806f00d6469a938cb3907c62c3a92fd25f169d49be122838ca4db0b2c1d69142a4d72cdc3b08b3aa4d318445a652678e562b7a932cb4b0b6a2d6a8b5d16b0021339e16583ad0a26339a72dc0751cb5498e10b8328a4c315a48ff911d1b5201cc8ab525f972e18445bc525d903e17ec28a8cf6a3a30f248e84fad9f5a314a92dce5710bd49666298ca91a89470672b885f23822cb45748edb1631495e42f91c115d233cc58c5255a38248b4574525381da3bc26dcc85f10b636e43af8b2918a62cf28e8c83905921a5c2b891d0a4a32cfc927c35315c549361948105066148fe2e58ff8a3e321fc91f91f0a497019c7788326a47f1ea49204441860211041814d439a8648fc59352499652024c57d5247814200ca78fcf1f1659491640b8514a4872cac59086111635490659283df16713c867908b52a47f34d4594523d819a166a91dc0cd21d93dde26d8f769eeb136c7ba52399642))) (q (ReplayFast.packedGroup 6 0x35de26e92a09ad71f3412193830daa13743ac4d419e4a4fd265ec4db0f6e24245e3806e935b210c15c83e3066a36f2484c6d51a8123ce9a98b58901b21244278b9a900f484459b4801909e0b0475e46c18c2230d46258cbd1ad50cf60d2833d1d8224247ca44eb85920cac3f193e922ea394a229c8a31f56304c4d68d2286931b241a4408b8b661b0435f86b5101a200440383930c22217c4ec89dd1306328c4d38d6b18aa34c478e8f110d1a022c27589fa858f030406589a918a23792162cc35189626546bb8bf4834716cc30885571092314c4ec89dd1306328c47689a718aa35ac6988f1d08a60b1c16281a30d1e23040d288f30175351e16093e51a8d509e45a82ad0ee61ee43fa54258f9a22ac15687730fe9508e4c487529bb7101c6ed5421801e004c00889d0a83f140c2a9541d84da1bf2a0dc8db11be230449080b105d20bb41a381f4a8331dcc45487b527a315443f953cb817215fa1cec39b07391a260128688a6bf4f449e551a785b2469a900c629240147a63419412a223065c8884ce187823382622c025188934be41d8d2e9fe70edc7f94ce3915e3eac6e38cba8e7322cc39c8ce318710f4642683d0a2b300948ac51d1809a47421cec84907391bae01286ea9c5b38b4029501f827a407a10ec815043903f641a80fc92cf00bc4b34e6f80624d7a6dcce6f1b7141f673791e88d3f20e483e402390ee008a34ec69f0d394bfe31492fea7c30d649f051a7903a469a947c3fb251d4a9e16592a6a40348048c051558da64552a09c025015d44460389110982b1d1c60a4ce1809a33827ccc5b31f3128161658a0497b70b745ed53fb905e504a90dc66f2435474e36491d2a5cb19d497253d1a7a24fea9c3c8a3270d2f768be8bdca5cf4b9c7534fcf8c5e3f3a930c59524c146c60cb91b0a2d70b5c8b54c45909a311282ec01920b9406615d90188d4316ec3504cfd804a33f29bcc62b26f13a760268e9c9bd320b46f453838f9a4e0a7e3c6731f8d498e41d9262a2f71e348bd5209857648228dbd1b707d5325e4248c969baf00946eb511590724452535c02514d5423e2b6908e9a5f1b4c69750e9907243a29e9c6c70e2541ee284907a810315b404050558ad2415281cc83720713fce1648ff29c5700947154ea5804a3a9273bc6d71ced225601288949ccf0da4733534191624d029cfc8ab273d4ed636693d2a67b19b49da51818c524cf25d2c2dd174943ae1ac9180a07f0b348754fd380ea40fa7e2c8371f8921e63638878830b06147e949c988c62722023c271008d340615d8611109239c46ba46958aae340434686950cae069a309c0b90c262a1aa0bc07b00fa10caa0ac77b1e4d067e0cf868ea82719546f4541191464e1c41c902f1efd4ade3b992b6a81f0234118540d9ce2495aa05c83911420cac3e187c124a55026364877b25ea1bda6dfc4fd0de934566df858111e6184c05d45638ac63452a03c6c90d2d3f860fd8fe08ddf125c37754058a0a1bd2642cd75190a340aa01d21f280326243ab4ec185820cf476053e3882e275a9adcb7326b62dd26dec8ed04b1357e6af825899130b242b8856f19124f8c6de40d58136057406a4bf5856e20445fa82fea7ff129425b53fd802e15c49e685fca7f73c149ed8cb49e9b3d342be53f994222b524d6c9ad10dd4fde9248b988faf01cc3eb53f58a121e729f9c6cd0cf94fc60fe88231ed61bea9f7c06b00de01b4693535f806e01bc9af53ed80222ee268dc2cd1a354fae07a80a8a7d3488c51753e784ce09a41814d33809e014426a862125da34ca4dbc00f136d4f964bb88eea7c7075c01a4f439e862b529f0c2c921fa480a9efc073009e18842668d32a73347549cc53dd8ad218a420e53db8f1e18b443553d9882e04529ebd3ad26f5418e2fa90630bf90d0606f834106294f563a58a3e9f0318447c04f53858221241c98cf907b63d4a9e9c79103f21bea9e8cc1310ca07f437d53cf95f2343c59d53cd8a5a13829e5cf5b2582314462c8872a793314443986fb04da0f329e3c04f09c14f163149380a787229431193b5275a4f1440b85711a5622744e193c312194f1631188a508394f0e29685f8a7832c8c3938b28a77f2cec19f8b10a77b2cbc9ddcf591661465e0399196a77320e420a88a089af01cc00b84d7027e17f29dbc7411f2d4ed631188a51e76107297fd2ff26793b061ed8ec08e43229c39053b396363d6458e53b186b603c29d7c5310a5a11cc03753ad80e601c43e953ab915a33327e3c8ad1f8d486e6db87410c4a486a71cc7cb1c714bb68ea903d0be9486e09785f89a7f028469f85fd09f617da857c4dd07d64bb485751d38c5642046db8eb704c21d4a8e4d1d32392486a50ec4db1439438641c90e111414ea60ad8d32a0eb20e444e829b20e94e9e26d8a3e87a7301413183d28e9713543a553a58fa622829d1c4070812272a887c849221d4e8602785091a654e7e3e18407113d4e76209806b263b15c498e539b8f121e5409a92d4a56f1b2495b53998bee1ab49cbc18502b647b29cac4cd00a54e4e27d85fca5c32124970539199da3d6c0c79156a5cb136c9a392e517c94d7626d935ca6ff228c3da877526fe22629a3ce1f256d1a461c988491896254467c836b0eb61a42429c853268d4e3e1ec889e84f320e413c538d869e07c29c5cb510b6a2d824dbc0110026) (q (ReplayFast.packedGroup 6 0x265251ec8a7147948ce1169232a9f72ce45c68b251ea62c3a6cecd9d10723f0aa7cc75504be1fdaa7bd3651081310643a89d7188204528d5c467225f1c8c00d478186b60caa3a7c889111a224431486770ad228648d58ed529361aec410912f0e9e1e043aa85fb06f621caa7ac723172153ce0fe87890df948d62079234a9e3349c20494d3089153be59c8cd5161d53b66ab93eea9d7103ca5a4869827a35a49fe85fd0a421fdc12f826910d148d6183883905a2435451587c30f8204ec6ce411191564d0c2b485f7113e1f049cb93811eb6165c0978f3d022248d2a74c6cd03f21bda745c0111d15539e86a94b4a9cb3144029887304da1bda9eec8a727b9300641c8c00a9c7119c38f89b6a9c30b5c008823f22d20e12a6fcb8d0e3e2e12a6eccd5167148d62259235089d536e59e8be115f53cae435886f26e6374c7954edd914e3b72a6cc34b19650026004886ea9af3a9c42054d582723e12a69c333108153463e2883711322fcc36790810c522874a6288bf299f102404151af8d8e46bc6d486f5285250faa66d0cb1081532e7548840a94720dc03994a2a9931b44369806aa98f2e5c3938b84a98b20dc3e890391132101c45f54c3914a4f72a60c8ab29154d0e4519342a97f20dc33a8677010552f61d782a9088d52ee84086270c52179c11a9299117d435e41b90d6a63f520c41b830721aa103c16887cf263e36728bfc83722fd52e62b486c719f61bd4909882120f64afc16c945ea2ff46bc369917ea96f335408a54b5974e2102a59c5690c52167aa58cb83295f1cac57054ad8ad235a4a55d4ab090600c401b84fea95715a42cb86271cde154ca54c49f0965529e83184e11f0a013c784433d9f86275c08a887513820cf44cf54a5859646cc1da82610715528e450818f1f0a17f42348dbaa73b15a400b82d9027a4e7407a8bfd0b2202a2a50c41523f5460e20a90aa849b09348c1549f9e6e4aaca32932ca93b0b449574c0185a63002a4dc6750cee004a9aec5690cea1f2c26d935d0bfa1b549b55499801e004c01854978386058c0b3859aa92b003c009801aa92315a4a48549381861672a48d1ff0b35289651292f700d94f1e5b98abf161a2c8c19e8b5881a715a42cf91ff01a611c49e3548f92f60e22a46c67518fd522e20390aaa74f1f1c9d354898eb61bd43ae54698f921d62a1bc13b082619dc0388073285a48442b782cb0bee51a47929436a90f1eec84354858fa201b424f8dbaa907104481c5481a8be52041bf9039002552063e7947f89461c42a3ec2170c8551ee038806b05b24842a3cccc30021358e4218d6310f551de12f82488be317c42689298a8eb2cfc1f18b14a8e714bc2998710a8e313442fd5211a4220e32a37c28f05161c4aa36c291052a1c4aa35c23d0ef21d4a6b4c13d1ad22ff2a34ce431b5a39060278e40a8cf136c3e38bc6a8cb14b42948d2ea72708e41c54d69a72635a2a31c56f0ae2517a1bfd45d00d20dfc389501fa692407aa30c29b0fa9517e01a80370e2d4d4e03a80730ade4aac2fa5281893e41723c1c62d2146304c3178be7047a4d4a1bcc379103e44bc3c084d510e64a042fc437990424c241bc878310e544c65a48b59170e44c4343545d8e2e2fac388529d893e121451251af8a5a14a438850a1a53a428437a4dbf9b7e04d462891af0de936fe2fc8dad09f236fa9d7c52d19f617f409e9455275d4b4e29484b2a5970b5c9658385071a09a4969473f8d7a1cfaa2dc48f096551669a4886905ae01b2a2bc6cb0d9a01b2a2ac6cb0d9a01baa29cbdd090a01ba64ac2d919294a7637c8ec3141a4a72a28c5490cd61fec157843d23aa1ab294ec2d7070932a6421887f195237ea93cce8524f20f8c94e4fed90863fb2a27c2b104be09a41c2544da3aa4afaa25c8171fb217daa24c26528620e2aa23c7730d923bdaa22cbfd047e08d495f806ca8871b2471483bf09aa1df4825533f85524cfaa20c6c9047a36dc3ab543fa4261bd427e805290fb210c43e48f391e62d6a38ecac1158a1c7455f421fa3aa087a403c8071671484e37c826f0de943ee9098b0e9aef2fec09d931d24de01aa5fdc07100e635da54ec06721f5286e50d8a5d153a2feaa1eca1314aa2a545fd543b8a121e6267dc6cd19f54d269a4838aa8731ff43f9828f05614a1e3b08af89dab0b5c76a5271a50e49c443f52879bd24a1a27fc4bb097213fc2a9543784920e227c2c5fd1f0a17daa1ac1e30661344e19a8d12a867102c2068067065950c613883d69bef09b46fb536fa6de3af2a17c033006a0cb29a9d35323c52fb65f6885e93c3210c308865510fe2784698535189b645f42fd512985961b5c122942f22521edc008813b07164d447f1505390f6210c829542f8f72090c8945053967e414c58a4e53943200448b48e52a85b19dc9ce542b8f0e3762a14c04f009a1e629fac04d03fa2fba9f2cfe300a604d495349c79ff6271a9edc54d096d4e0e1658fe31fca0bfc0fe80cb00a540d63be9034a58f1b243bd92c70ded4d4e2f68388a59f28647b98e5308cd3f7681389ca9b3b019c0098ef11f863f746ce50918eb245f4848521194560922829cb9b2276414a7cac6771e0b104c44e4ec19e0a4f6c8514d519aa223ea75ec86b259e21b26b5c4131ca528666b582d9027a2862729c13b24de01c433b8d77273936f620884130229) (ReplayFast.packedGroup 6 0x4a862e6801527392f7603a84910ad251545ee81f904720b5c8a9490d8b9a00d406984911c9a18a48c690810c56243440a9212921b368c9d687d3121a070444e88bf06c652f28c6c491106e52e2726c5690bee2ff409a8bd2834b104c09d8a2a81a700d40698629034a2f462c78ba30ad220dca418da3241e1f3c2fe92c9295906960d28ba3006a4c7c76e41a581a600d42b485cd034a16722f8c5ed02764a840088a4a834b2e8c2e686290c4e42042b488371b461f3c2a981a5082604ec7ca85fd1f0a22fc2348e4d253242a40d8810d04be111a0d2d48317a20044a4c84b481a715a401a85f7026a17d45fe8bd3235a36a4907804b8a52544201ac04b092219dc33a80352102034c0fe9213034a355c02386fc834b1b2c36686c728ae46aa069c0352102012c24886770cea06940698a531f4617c40078407055221041998447008e50722f8c6770cea51f48c641a58be200d431490810bfe012c33b86750c96034c52981a528fa53340d288bf1072105416a889b17d654920d2c87513963cd408a899f1382069446e547d8922515c90940d3806a189c02584910ad217342ce80c301a619dc33a949b002239ba2f8c0350bce189c840804b092217c41ff9299255e0984132881d0df517c601a947d0be2527652994cc8be300d4a3e804b0cee19d42f894b510ea16e44eb547d881e52722f8c4910ad217342ce80c301a7515c82140358096124433b86750ad23d6c5d580d325824bdc01a85f123fe3a3c8d791fb096e50fc3669457293117c6025856901a619dc5d485cd09224b040e092f70cea0b2c2f883ff075a53841c2947d293649fe93f8c76a8fb515c1448821111211322f8c5690096034c165833d175600d45d485cd09224bdc72886770cea22fc2f88a5f9b3a2f5423345f18596104434f94cc867b1b1c80a40358ad22ea42e6849125ee39449608f5b015619dc33a8cd121c64d7c62888911112207436686cb28ae403401a83310679034e02584911eb615a45d485cd175619d479e85fb28fa46bca6c8a5f01a6027404c950b107217c442040d38ad212447ad8ba90b9a3cf42fd8bd32a1a034c026942909c21bec8e1c01903fd297e025856909223d6c5d485cd1e7a17eca6c947d235e2eac33b86750822297c8e182d90132542c630869eaa17542c57d8ab11965542e3918841177a0ce458751c38922470c1448f5b0ad22ea42e68f3d17a654344bd816325b20d8c2234a5f917e297aa6cc6770cea526c007950d09c1297e2488f5b0ad22ea42e68f3d0822470c14a889b183205a452f51af906e46baa3ec5690096124466890e3111a2224a3e948f0e462beca6c8b3ca91f2bdca6c8b38a8fb33649e981d728f9470e64a91c2a8fb1b1c7614dd3a626374c3cb8cf72a25012e33b86752a16012c3e88ba2a5ff3f8ca7051cb85964aba8e1c5690b2e3d6c2e68f3d291d463e314937310d621bc97f82710f2d012e33b86752a16470c02586290bce189c2b4947d2396005416780c90152463c73681d52a3f0ccca5dd4bb1081463e41c84151136463c45f51cbaa46012c8e185e50ad22e8c41b8fb32a3e472c41051c3809619d42f386770ad2548400791c32a4e2e8a8e1ca530186543c07591c2aa4f20dca87841505aa085ca92d4d30651548633b86752a42526c95d5521809618a42f285692a42548e241806d1746339641b8fb319c95486a908a53174620dc7d98713042e535aa90d50f1072105444d88bf06ba1f8c0368ba32a3f3ecc239550fa9ae52ee5d08727296151f62f38627082252ec7ec889a809719dc33a950b0cee19d42b4804b1ff251f416792f70192123488e81330142014ca89950f2a3b294ca8dce871081544e9898cb520fd543e20a8c87117e1a7aa3ec04b174615a441b94851f6619f28fdc4691cd513be27784e90d193b7652995188be30ccc7548ea7080e0caa239c49f08e5012e2f885692a1e423c529804b24c2166c2548ba328fa5462025d08f14a6005c00a86750ad23d6c8ff809d0132138427e8edd23f61b640259518a3f720dca89840723f65466a8a951795622102a8acafb0e4e2bd2a89c8bf2306533276ecedd1b8621caa87c5f10ad2543c241926100da166c2549511a2aa2e8aa87c6752a1a17c42b485971eb617348ff80d309c211a400c8d9117453d1601c84b69b2320dc7a28d90aa1b013c2468bd28be319dc33a85f12a17526c00792bb80223e4c4db45f18cee19d420885f105964aec7f194e1070a08d49f252bb8ad20b2c24692f7174640547d9c6d10da601b22f8c5f11745166606185cd0b312f4e2b485971f663d6a2f8cbd3082219dc33a883711d222fc2f892bb09c242a4a8552bb917e15a4028848d040a49cc03682d9027a32549a482911b8a3a9c6594c2b8b6221022f8c5690906127c368871b08e60a442f84bd3aa1a10442b48c2b1d7a4034439888921460eec1de848d25762f4c2cb94b3002a0b648478c950b62488c14883312999543620885690f26374ca8682cb1fde31749b9823f027a222403688210da22e8aa86c4110cee19d45e992ff09c2428ca85cffb29c201b297fc569091a13f497f85fa97a7005c24192bb25fe2f4aa84c4070f9a227a48fd46b123d541e1f585f50bee13540978e1f240d54163649212aa072e34a80c723172d4d763e584db178e4d72a7fc5690bee3cf47ad54fd8ac6)))) (q (q (ReplayFast.packedGroup 6 0x8fca1883d71c5e4b2c15582110fee0d84258811a899b19dc33a84cd2936004479a8a4b006e526425c85cd2315133633a80350ad21334a2b90430df250ac90985cd21023d6c79e85fb23861382266c569006a13342f2897b211930661b0811892f73ecc4bd4a3d8e3e28f25e9cba1108128f69ab884092f711cc7ff821300d9133601a87c30cea15a42cb8bd32a1a3d6c2e6897b02ba17ec270801908e211a42668d9121191d3ea4785970b621c7c74844cd8ad2165c2e685b1006a1f0c2088c83183222aca664035899a19b461d85c9006a026c7654035806a13343368c3b1186530c2b4861f17ca0fac3a78a3d22da2fcc26688c3174528f64db80111ef51d3e03887cd147a01b436b874e983f09c41378d56899b13342488ee7006a3adc2668491183e2e8a7c9cae30ece2b8260fc6750cee003c3e68569106e1b3c60f8a37013a166c25487109d6f13342488eb71dcf2e8c01a8569106e53445f986cf17ca45b41bf4edd8cee19d436b80110f9a28da75bc035099a12442418ba3148720dc36787c5297e33945214e8f808e41fa737c83911f5374e9ae8d6b001d1aee2e69492899b00d435d90812a0a13325eec8391dcd133635d84cd006a53445d14ab196c22b1c57e8b1506a2400251fc07309b63cda35dc4cd006a15a45f283eb0bea17dc26a86bb25824bdc2cb80530b6228f451f9381272201ac5f986d7059a07dc11d915294bf3a4438f94ee947f00d42b4813b26320b2c1ff8c1f14bd28f60388a19027d1aee06984cd806a19d433b84cd0d76179451e8a3f2936019c008800f006e25e45d14a3f806a179451e87cd146e1b3c5d14a3da10218ac36491d31b6e3adc3e694008f3b11b47a2474f809e013451f879d09ba487235dc6bb099a15a47ad91ff23f63a3c2b48bdd0b2d1c1e5589031155d1aee01a86cf0f8a52fc26680350f8a1b3c41b85691eb6307c8ff809d09ba01b40f08712899b133433b8675006a2864729949b00ce003c01b801b12f219f63918466899b19dc33a80350ad218a4a5984cd23fe137426a867d0d764b045f393128d7728f45d186c9279205a4755467d906e307c36787c5013a1aec6728082899b1d3c9b744b5a1c6463a01ac569006a187c33685c9187617d425a8da900e6151429486a70d5212ec456815b037e042c76544b5a56600d2025c5450a521aa408584b4806b3b742488035009613345d18491091a374c2b488370cfa4384164920f104217d431587068cfb12442468dd3298a498424185691ede18ac33e8da91cde3e4a33ec8370ad217f47eb8139299219f40354fd78ad217f479b91ed002a3e4e10c90889edf20dc2fa9215241e36a48dc8419113245fc714843b059e0bfa6e9d2610ad218a42fb85f523d6374a76ec4cd009600d42b492c11dba3e4c7b78839059220845d18707a1c220e42b494c50f9e1b443838f85294e0cc40c791ec9f274b042b48f931fae2054a1f9213210217d27ebd2c10ad24fcc7eb90810c4e07f490986fd0d96011ca764fd78ad217dc3c993809f2720dc8d786c727e611cc531945e9edf13345e492e92a353d8e9748bc929993b76266804b006a15a431485f7278a3b743c9881526be2e8a76ec5690c524ba497b93c527ba2f2441b94c910420b24a664e91a78e2cda266c4cd09222e8c76e862b1d2213342468483009600d42b494c51ec643843e78d271f0a529c8dc813913c64fba7b1c4cd0922543a76ec4cd09222e8c2b480350bea13346d48e91241e4384248917f211e3b72748c4cd006a012c9308e910b624f74a6544cd806a133406986272102012c48692130d9a18ac2b486cb27de207440a86291ec643849d693cd27fa455c831859d1f263dbc1984f938b621014835884115f60d2c59e4f63806a133406986272102012c90986cd0c5615a436593ef103a3d8c2fe84d71f0a3a3c25980730b9a16449f54f63813616745e8c5b129ad2436363921289af14a42348f84899b2e8c01a8569099a17f448686290c4e39bc26b93fd17a139be00c84e1279a14a48aa44d7806a15a426685fd1d1e012c48686270c564cb426b849f29562f762e68f4497a34384a8744cd921a18a401a94c50ad22f4409c800f01361f3c2ce90e109992f4648685ed006a20dc02585691e6e53244108473221a543a486c03501a51e4e9d6818f114113362d885cd2a310ad602784d100d604fa069c56926d253fa025c03501a6012c954918d056a124416590810c4e07f41da81a51ec62f748d994e10026164473742b5806a012c0698491231a4aa416585690bea17dc7ad813b056a01441da8f6317ba49a215ac13b0e2a133427e82b503f63f5a15ad2bf00da49fa025c0d3006a2434025879317a212347f182cb0ad246b493d8e4d047207dc1c2827307fe0ad2025c90d091a120c01a85690c5217d48d684e10a5a012a7b1c4112689243601a80d3121a2e8a726d4451ec524361658569106e520c80a86d30da224346d1942d0f9e26dc6b48f92921b15a4314900d0bea4bdc27e932c81a700d406984911c9a18a4486918d092215a441c90e105a2103c41093af0fa64c74a2b490d806a034c8c684911c9a42042b4890d0b3a4b245ee813d018617f4747852921894b2648680d320f215a401a8d69121a034c2488e4d0c4e420467d8e6f0d96484a486c03501a646342488e4d0c5242049508bdd1219) (q (ReplayFast.packedGroup 6 0x4eca714081814a124401a8e2f0bce0294088858f0c56034c930848d0906124404e8569042222848dc81c3099a105408e8d27095612c48dd8535211a17b4844949f064a0202266c569232e529c2664211814a124441b908c8223179c05280d324c24d9a069c0a50906027401a856901a6483c3e187c10bea17f46b49081027648d42f88e8a81a70294246809d21aa034c31590810b2a307c08884cd14a6393a088d0d5006a4d0c2b4912501ee0b64a24886881a7027405284910ad217d45fe8da922fe4232052c09d006a15a410880d3014a22ac73087bb0f82044431590810c4e349c204889d102a484c8464111806a15a42fb8111031e4e02730c035115615a49bd93810c56420431382af199e349a728c5470fed392ea6a8d268d77294c119c2331081029605285e794a6532a119d3650bce1c7c57a40a5814a189c840862b01a6027401a856904661e54a7492130d761b2c9f74233806a08cc717c7bb211908ce05286270c56034c108809d0ad208cca51908c8467173401a85691a4e08cc35d8f36947b151c2948f448bcf1c7c8c48abe82270ac43fb40d38422027401a8e2f0bce22ac66683ff147a227c44e87c11032034c3159081055e0ebc0d2844d29c211240099499038200dc08984b89c5f00d42b4939b01a63c1c37e8c8b2102189c0fc86cb10d226fa2f3c035013a179c84092351c5e527251ec035268615a49508e4a8bcf084404e8035268615a42fa85f717fa179c09d85b1255639449e6852d00a239040088a3d04921172728c035013a08442f385b11c5e393e86a94cc9c5f084404e80350ad217342f386271c9638bc09d8413183e17f47ec889d09ae1fa42594e4b9ad204f411985fc9c5f027401a82110b9a179c84092350ad252d42f885470966128484645f1802617c47c24c1f8276104c7ec88a0947b004c74545e78ad217d42fb8bfd02764aac119801109c200dca4c854d1c9d08ce2a392d2842300d404e856900ea01c43e1939f014a18ac10893b90466005c69f8f8522ae5274266c1c30b9a3062119c211014a189c315807100ea02742b48f3709c211c4a1f80350f8601d4052862700e202742b482111e6e1384315813f09ae423441b8dba842300d40529081013a4e7c3e194830822435445088152426046e5d394b5147a2e82052c0d3013b00d433a86770236003c3e1809d1dfa029416780c90466420410882ab1d1e22ac3fa4211806a046c33a8677001e02743e18efd014a08cc7178211293908ce246911d1ff6524409980530556307c746421182360294167803526860274248848d0cea19dc00785691ff213340ea83330421029604e80350cea19dc08d800f0f8615a4052862b2102179c2ca82ab046622ac20387f51136011c40c844d089202a40838e7c9c5f00d484082ab09221f0c41c84151aa2085c321829d094e09943fb4233813a1244119497b866616664208ba10e3e4d5a119cea904233a5442040a5813a3bf424680350cea19dc08d800f0f864474108813300a60aac05288ab0ff612bca4840a5806a19d433b811b001e0274246911d0266014c15580a1014a084477e87c3211e524452984af0ff622241b094cc813b046c04e8233059e4bdc06490811d1e3b9a119c5690236027435d8a53006a19d433b800f0f8608cc31590810f2a0aac3fa88ab299508ce01a8017002a15a41088f5b018e47fc3ca84e10dfa01440ff409d806a19d433b811b001e1f0c2b4809d059e4bdc0648bc92102179c2ce80a91d1e0aac73688391aa2085c1198e90813b00d433a86770236003c3e18569013a18ac84082ab0b3222ac20387f5008e113435d8e7c8b3319d433b811b001e15a435d8a53299a20e46a882d506ce43a204ec0350cea19dc08d800f0f86005c2b48211013a22ac1568e0309c24dc21b0c415251508ce25687f6813b15a408d859914a619d433b800f1eb6026404e94cd107252846a84211802e00d49a1813d1ff60b64208838709c2153427e91ef1c81046e33b8675006a0d8424884830236019c00889b7006e1c7c748846682370d842468483023619dc33a80350f8601b416692ff24c225ec3159081055607dc1198e8f234208443fb8e2f1c9612c47d8949c92f719d433b848d090601b497f9261059a3bf42488035268615a488e8ff91ca225ec73089c32922363c17f84af23de0d921b0c11b0cee19d401a92c106c2526c0338011006e526474884b70a9a014ca798eb69dcf07f437e4eb78cea19dca714e918f76190a6c8c79519150d8608d92c10cee2f240e08e5125d200d41b09081055636444558407077e11326c8d4cd10720b2420a8c3ba9a60caa266c41123950d8608d92c10cee2f240e080351eb60d8445582ad080e113c17b844c86c3046c7ad8bc91ca24ba42b4836123fe53348ed897b08e201b21b0c4110596533441c832b06620bdc1488384823719dc33a8035099a124408d89b70e3e521c233411b899a120c24880350f8601b408d862b21021654155823304220d84a60908c86c338bc1b0949c84231054108829c823700d43e184cd1dfa12342489343023622ac15684070ff6226c3fa84af10321e6c96b949082371334241806d0236394452994cd12f720e420a821105a60cc208dc4cd223a120c0368efd0b9a046ca4843618b9a392c60c411b8b9a00d43e186770cea4d0c20894e1026a) (ReplayFast.packedGroup 6 0xb3c06480a90326228440a83d30ea626246ab4139806a02043da80d3210218ac70f81391e264c9c0528115001e292c420835318ed046e08b803501021ed406990810c56387c09c8f13264e029404c9317268635ac6e981dd293200dc2ca85910971045e0699081006a02043da862b1c3e3c4c99380a50132045c09f806b034a046c4508189082e3d24a4e85cd0186306208dc8151072322c08d41a597e61b3c20b82191ffd04fe0408035014a034c3da90810c56387c62081398a8e136ca7c4117806a1ed49a1935d123e35ac8438815255a2282088c72518ed034e2b4808117ca029404c80350f6a541c00890871c7a0fac4df40a5813200d404093170f6a4d0c2b4807114324e7c9dc80d3022218ac8408e1f014a4c9c74e823705564cac40e86c90bda01b48c280c9015203d44bd81d4822300d404c808107d61ed49dc939f00e20444a4e40d380e201d441b8bf30d9e0dfa04cc03501021ed433a8677013222ac069949b001e004452581170c56420470f811d855e1fd208bc03501a61ed413c8fc30ad2045c79a8ff911e2270208bc03504f2342c7e140d3806a22ac98b87b50ad20ab420380d30ff618ac7d48f5b095e166a04cc6770cea15a404c811d1de221d40088115293233f44e080cf0b9a525c08b411d810200d409c8081013215a47fc8a53023a397ca66411d8ad202647fc8a53010200d498b87b51122222472c811d0922120c03682cf0192166c09f8133015239b4a6984ea827f387c02982ab1d1904762b48e591432167c97b8a2523fe52148fd4099810200d408e8099027342042f28e9c823b19dc33a8c40813300d404093170f6a026406993790102026472f949c81a7387c02982ab0fe9029670f922e813b1fbc1448752813319dc01a8081014a120c08881c5268602741e780d31112124404c811d14861aea04cc035010219dc05284830222294c04e8491262e1ed42b48e1f00a64cac746921900da166c40e86cf015602641b08a5e8223423c9bc934f00d9034e98b87ef05564cac029806d26f2071408e40a58cee19d401a80810f6a02948408edd23a617949938e9d1f49029633b86751882029401a809d01021ed42b480d31cbe044414b828d0ff61fd43b9859f0b2e02ac25689790e9d04467c783490272167a052c6770cea2244052949b1e6a003c0088a4b24ee2102052c035268602741e7867701024c5c05281111c3e014c9958237243209cc3648202827302ac3a7411d82663cfa088c08101a6027401a87b50ad20d242cf80ab23fe031c26e806d17ba33943a740d38ad24da2052c5690fde0aac995928500a601b4063859e813b19dc33a803501024d0c50c8e531ba6526c6ce8a4b187d020601a93430ad20274040811d273e22ac0528491090612340698e29022217d42fe862b21020abc6678e4b272e46d422640a5813a00d408e88ab273e02042b492c11792294c05290810c4e0abc1df8ccf29e20efc16583ff034a3e8c22640a5813a00d408e88ab01022f24960939f0ad217d42fb8de3027239849c887bb014a38a43f54139979200d4455939f07fe0eb409d90f7113e113495580390f821fb49ff411d8102027401a8569023a18ac8408627027e1244241859503ba04e441c82c923b63a3c9f381c30f76483c3e086d920c6456ca1a41c3907200d42b493b911421fdc8dc85471a4d04e6a4e813f006a1244717809d0102047431590810c4e04fc241859503ba00d409c8547232e228440c8e8f27ce1fda09cc09d0102047431590810c4e04fc241859503ba00d42b48f85038601c48dc94a3027201ac45082cd03ee08746778302838715a424194a71f0a165431390810c56070c67b8d271f623a3c15584b10fed077601a82cb1fc648d48d994a5034a0bfc0fb813d03860d9401880331f6104fe08e90810c56020401a813f0f2a3b9a09fc1dd01022f2408e86270c56027401a8569042220e48ed813f0f761f0c3e08d27082e22743f4879c827f0b2441c86270c5600d42b493b91142105c693813f1aa203248448319271104fe31585690a8e2f2479b813f09ae3d12108cf63010107760408bc9023a420404e8035246a527208ec081013a15a42fa85f71ff204742488da900e601d41089261067a12ac90a8d53083246544e182c923b6077418144aba4c236a4039849110720d949be8a3313850cf693085690bea36a42948075241e123424888371ede34bc844921505920c6451742118ad202047fc809d023a294c24682cb235a49ec7f181f729a60bf208ec56901023fe404e85f70bea00d497b92c10b2e16c4042811d0f761f0c3e0821127220cf4a1f86cd0d960ad4996433da99a20e416491db066211c40f186d8842304eca5b8d9c823b02042b485970b6202747fc811d2722228441c94cc823b020496092f70ad202742fb85f5006a0b2c09d811d287e515419e86cd0d96515c236949927b64cb208ec09d010215a47fc85f5006a28f42b485f702760474208908729c504762b485f702760b2c7fc85f5006a228441b94e31c9a3f8c052c0390a9a4d8425b4081813a00d49a18569014a1244241848d01024e7c45580d3022217d42fe862b21020abc66791ed272e392c8dc806b21ee22742268815103233bc1369152822322ac9078da90a8e333c3f982af0f35034e01a88ab273e12442b483ff21ee227c91287c10bfa))) (q (ReplayFast.packedGroup 6 0x1c7c59b4bb9973e247a448cb3708a71cac568424b91b22102069c0d30496334466b8ba28497092c41c8957022e2ee4448845316be3dfc5ff93e2912320e459e8f7f17fe4f62229c0d304962ee444881171072114c5ff8e2488a7045c4ab8c23199e114c672c8390f024e92667c83916f221d420b8f7e984720e486a840f1efe1f4a448c11716ea2e2c59c889108a7114c5f094109773034c09c4a4384c20922125c035147a092c01a8b9f14862ee45898453174e3d625dcca431eb22e9c19f8453167922465c588a31f9e31cc75e424b81a600d485d8e3f0e4608464488b3881a7255c08b883701a6229c6bc889d18fe10244eb8fc300260842069c1171842034c5bc8b5f29b6092ca5846c1801e019c3604781882e456c8858bb889af0b243c040d3975e034c125cbdd0d8e39bc26b811712ae26342b7824b22fa01ac611424b85921b1c01a821503f6079c8e8824a98cf0ccc41b88a10f9e492c75482c9065603b4556478181da1e0262ac02f00563de45244bdd976e2f72611c6c7106e003c0089480983f2d3c5af8b3d18330aa45894bdd806a0262052c9d7001e004c008899f136e3cd42ab80a51389135e08b803512ae135c18390d5081e0b443e78d9d02760e3490881df15162ed6199809889af20dc4ab84d708262ed4760888f222d2f2620991692929135e41b811711421f3c26b881b176a36fc94f8c12976b045c6108bb3a9622ebe3968f0289af20dc08b88a10f9e35a426b8cfb0d8e4a4ca2f84852141135e41b811711421f3c6b48c2112ae2ebc09d94c90bfa3e1426b905d10412ebe3e780132575297e58d85bf1641290e01a86d88ab7312c4a883930ab528f65988b9f0549259e19c8bbc92af259c01a8b9f022e255c3e1939f277228cea7788410e4a23645684a2585821b8a4e0d1570bed26fe3ca8787026a512a4bdd4ef0e3e2cdc66a8b0c92af259c0d246578cae255a4b3c035173e045c81c8407082a247e5db884091b30cfc5d9489185522c3a444d3651eb11f8e16486c1066215c469f46c185920ca49d883308cb7227c4508815102e196a33acb370e4e2cf22f8cb130e4e2c32288c33f112d068e01a8b9f0db1045e33b8675022e14442f3408b804a022c5f081a28bcf04442334511822e19d433b80112936003c41b84ab290e006a255c00f002200dc0338727184626da1b0c34f1eb10aa619f8f5884230044007803528423e7479a811d86723d6208bc1170f9a04741b082a904f242f408e81170f9a0aa413c88390422286401a8361004a101c5cf864b0aae12ac288861110822e8c19986db0fc645d4a038bbd10d235d468088d913b2260c6518c5512ce1a1a288c117023a1c841b082a90f9a09e4a8144ab8f9a09e460442a9822e0d8408e82a916b61c8c5af942509550aa61088117143200d41b0811d0e42101c5cf87cd0c9617c415488ab055a509470187f512f6179a154c557004a109413a95030c2221a4424884120c22e8c1998339068a1b245de8fe10d823754a21898b13461a1c24c8f1d0d1a1a3c0718511033634dc22381450552014a434d049165120a63918b8c8be3045c1b0811d16ea1c8c38f8b79284a2dca108c03506c22d2c5d78035022e04741b08b4b284a08421b0c1170d9e20dc3e69017022e1b3c41b8035173e1f3433b867510825174a368ea70eb217bc26e8828823b17c43ce85f1217e00d45cf85f1004a0474325811714321fbc434888910821c941a58ad915c6022c1b048898e4a2b3a434cb9f20d11fbe01a87eb96961fa63928ad28f3b2ce43a7c72515a11b665978cd516091aee0ba89048be300d45cf8117106e1b3c3e68841175a1c4c10b8bb4823733e458d4117806a2e7c08b84070236335c3e188ab055a380c3fa94d30bcf112422790a91c5209c40b283d48237069408b94c12162179c01a81170fa2530441b8b9f1eb2046c2f893d3042e3a9a2f8d5151d4a3c0ca5845e7806a045ca608591969e163e3968ad2822f00d45cf811704072cc48498840822f045c01a8203004a2e7c325811d01a60b740ee8f5909d61c94568836115b22b8c35e808b164d0d8656c836115c513ae8328b38899b0d4c569411d806a04745cf87c31146114ca5a84b19072490a256cb1910a62baa255c71f16b1080e08e811701a6080c84642739696084638f8b488407080c33b867528ae50ac9fa92ff27c9045e01a8b9f023a1f0c33b8675106e084408b94ca842320dc01a8b9f023a192c069845319865214167820304222cdc0ea8ada84232e7c10882dd106e1f0c13994d321d109ce0128273092e1c4435985670e562b64568909906c3068c567427384e60cf659882a599aa2c1a139c0250d0e262c62585c1043b3d6459f833f16290846597884106660cfc8748b0484071f0c208813d192a319c1448fe30a9a1fdc02384fd1ff507765978ad303ab0d4c42041c58e562b4a0e1c2a515c5047608e81a5827204fe7128b8a82731c8c879411d81a6046e3e888370cee19d408d94af022e2e0a08dc7d1106e19dc33a872d0e4e2b6c08bc6c727a6084ca2e9175093e20a2069c035173e532a052c6b710a502665cf884081032d1c24c8b56806b00d4040866d11524bf2040c03501021ed4069862b2102387c04c88ab023902660699081006a02043da862b1c3e3c4c99380a501324c5c9a18569022e046c09c806b240e) (q (ReplayFast.packedGroup 6 0x1bda041c0a512ae045c04183810d82101434a46c1822e255c0528083070220e40d18613082e538a309c8a11ec22272041c03512ae020c30986c10812538a360c035014a020c30981170d2b2e8c32dc8ab2455184e5cf897a810700d40d18025045e02945cf8957022e20dc5f987c50d9e020c1ec84090db228f42ab8713040e092c59a8b3f16062cdc58c861110920b043718947175a0c4224ac1df0431068e05281a3092a1b243bd8e38892b045c052937f092a2e8a2c2cf8b228d125605281a30f96045c117872109b6196c8cb86cf143a1d6482284a11a5d068e052811726fe255c0d18b5f092a0e0485d4495806a068c5cf8b07092a334466a8b308a7720dc3e293d2892b068c052811726fe0a0e5af872716b1068e052811726fe08bc01a8b9f12ae068c6bc83810506502472494f6850702940d1811712ae0a0c1c0c83917e61f1436784170105068e052822f006a2e7c0d18cd1281252d2141d37f1745068e05281a3022e4dfc2f881170e424dfc15486748347029439081a2845f02944ab8117045e0a0c1838839081e3dcc6bb8d9c8507029408b82830a76205440b8893092a136c1c087588a7708bc0528117092a1f2c26d8da3178e45f497285fd103a04f465e44958506104c1ff803512ae2e7c7e18cd51b790a0e0528283102a205c40c84950f9638e45f280470e964c4224ac22f022e02946bb895701a6179a1bcc74b0c910a0e1178117263a02946bb895701a64b3c7b988a1002600443da912e845f045c0528283092a08bc76086c9111e1e0c1bc4495822e0294141822f11421b243bd906f0ea64c847554283902e20649b7930911163872117c117014a4dfc4ab8ba301a720dc5f987c50d9e104c44c808309b6519c50e9090814b0294069822f022e333445581a4846743cc5c540d3845e42fc117849501a645dc01a8b9f04660e54846828316223e9c56f4283908214ec3928acd0a761af41998557004a3a9c96d8ad9058218444728f811e9a25fc4e9875b08ea2a1c14186f50156331229dc4ff161d0e5658a83951eb113fe1a18adc892b00d408b8b9f01a6029411783ff263a255c24a84ff1156227444f8815102e1f0429d8585137e1bd22c2c3ff1156227440c803529ae0eb45f18385026a403c673453b806a36a42fe85f5026a39ca27fc3ff006a13fc1d682cb17c60e1409a853b174513fe5898d0b15f5125601a8b9f01a60294117811707fe4c744ab849509fe0eb41658be3070a04d429dcce703f607f412444ff8fb621044b39060892b1f6c5d1422f814a034c4ab8117106e080c5ee8495080a43843e7822f16be2de427f8afb0d82135c5708c17158913fe44b84ab869e2b82117c0d312ae029424a8117199a080c87087cf1a7e45dc27f8bdd106e00d45cf8be9095614ec1178aef1d4a2b5229dc405106e00d41ac84d7191226345d7422f8aae05c43088203004a10942e991c913b2274c4ee89831946253c4d38585150e3154420872d159e2b2c1708d010c262b7c4c1855d266a3c54362822f118214ec48b869497d3255c2028837006a21d46a9835909ae32244c68be89aa72bcc420834f15b134fe1838d3f1b39125608b80a5040600d45cf8495162635464208ccf86862b8224ac035173e125458390b51081125601a8b9f01a6045c052820317ba13fc66794d71aa2354c04c83331ad212545884d698666045c1a18adf092b1b1c2ab8611106e12546be89d908ea260c54380ab235e243481f86f50f3250eca3185152741354e3938b0d10820d0c56d4d51961621041a18ad899cb2c1c19c8aee999f045c0528203106e00d40698b9f12ae0ffc6d1931d0f9e535c1d682cb199e004c008801b0957004c25544ff822e02941018837006a034c5cf895719ca101487087cf1396354457e83590592135c19485d100721c3c27f4d5190820d3c5714d3f880a20dc168813b199e484410a8dc499cb00d45cf80d3162a308e420839586862b8a117c8c11192236c489822f072a04a41b74bdd822e029410185c1806a1642119c035160a00d4420834315a5080e41b87bb11562262052c035173e080c6a98d3f022e35a46a88bdd006a034c5cf89570aae210419980a5299641a43928233112a2b42119c725059220e48468fe122fa476ca2a8f7101d62ab2052cb9f10820ccc8bb8839014a08cc1648fe1095a086c19444ad9072105c885800f285d08ce42093650e4633941198611166a0d2c5794233804a495c4e984ad069640bc11944ad96761af425642338666009444a834b155e2be4a0586bd056e5032052cb9f10820ccc8bb80251b562e8c2e089d913a623b415b8c23014a08cc20b940a984720e47018c230e3e22544db8abf082e135a701c8391672119c44a841709ae2b026e9d1db0df207ec8be4d69806a2e7c1018d5101a634fc5ee8035173e255c08b8d531ad2374c30881d5966a075456c4dd392ae1eec41c81171142105c8438dd327a608548be898d2995374e4ab87bb1072045c4508417210e435c8dd80350b8227644c18a87108202ac19994cb210a36fe3698a2e9ad320e445f8c7f113a442c20b84ab0f01354e0698035173e2cfc92788409aa300d45cf81dc9a7f2f7441c8307006a034c5cf8957022e435420782d1113a22fc3e08d9d286e04ec1c681df29a62a2a693cbad277533de10e8b50999f04ec20983869847) (ReplayFast.packedGroup 6 0x44117455b8ab62cba256c899095a1f4c44e87831f8e179a3c1c1150312259c7ac475f867a1c8403389af010620dc3af8782935f020c33693ab086e04523c1c9d71f8e2cc23afc03501060cf441b84ad0b6a156c7e38fc310820d0c63b455b8b6a2c0c5d68840895b50847e38b2e80cf087439f8721006a0cf4041866d095a156c41c84372842004c0338ef10022275c117881f065a0ccc7ac455b806a020c3368857084a1d7c8bb80250f062d0c58e8b5b160e0e4c16083db135e3da42aa855a935f0cfc4af842f112a066c6658ab88ab7020c336855a8f0700d4041866d084a1d7c125878292cf332c8654783a8421b648e281b319951d7e3e9867510722262256c721010619b441b88990f7642c419e87210e7e1d7c041866d106e22742da824b086e442c8ad8841045e0ccc40f84ac849716d4125475f810619b441b88990f76170239fc7210f060cf4041866d0e7e255ca468b890ebe2cec1ff889f0f8253d23afc73f0e42020c336899f162200d45a682a916b91cfe3af833d043a1c8439f8967010619b44d7897b167a0ffc708889d113e205c2968ba30bea18848ea90a925ae0e1413084b0935f0cf439089670f06179a3afc33d043a00d4390873f010619b44cf87830ebe25ec5a78c1916bd25ee041866d0a92409c3e087f30ff6205c13591d50d5a17d42fb815b27291d7e01a89d728420aa46ce474b8ec61d9446f473f92ce2114041866d0f0600d43af874b12f621d41ff8e11113a227c40b879f0a5a17d42ff862123aa35b485492d713b60e144d7822d04c21cfc5e184b116fd25ee01a80830cda259c4bd899f9072103c44e497b8fb62ec45e089779eb242ea3a5c7db0fa61d2c1ff889e92cf1e0c041866d006a20dca46889d13ae50846ce8013001e00441ff85b519aa273a4abc013001e00444e248d986a62b7a390c7212186020a390c721010622b44548b3d0e5a2b42444cad106ae2ad2390c08311521c844348083115200d47ac8b4e8e430cf4444835312721c8403988370f9e1c9c88b8ada8e43020c336803511120ccc46c88ad11521f4c33a8721222a20e41648a9c91b30d4c1aa88ad11b2319c4478417210d222601a88410b6a163a3b4c7691ead21d63918b3890d30d4c570474ba842275c6ce861308cd0e565a685b516b90dd666a8b3a843b0cf43a58375006a08741ca8839086e3f74a81439596c20e545a84783810619b4209813b1f2a512c40b86210bed087601a8b6116a2020c3368837291a226444e9075274608721bac869083a0cf4041866d0f060dd49e18ecd1f5e538a1bac78310d20cf476094e3010619b420e889d0c464cf4296914706ea34aa3c1c8690106188c19e866d291a1e0c0078d2b138617e45f88dac90d3020c336841d113a188c0c7915d17e24bca3c1c0830cda3084a46841d113a0cf47ca8ec117921c9c4db474b81062294454914d172d0c464ca8cb1062119de041866d267a107414d889c867b020c336833d0cee20e420a889c8cef00d4041866d067a19dc3a5878310d24e7c71248698cea1f0c44f87e3851a37723c1cb4b16b62e2c58785b5273e53723a5c33d010619b433b80350e462d2c5ad84ff961e16d427f4211969608445ad469599ee2d8233bc8370fa2226220ec817010619b4311841c867b020c45688a9067a19dc34a80350e4200d45a78b5f167a466457d47218e462d2c4448b5a8d2b020c33693b90532105441c807100ea1f8a33bc33d006a020c45688a90ceb42f45d885b529de417c309c5b517a912c640a86f6867b00d404188a5115a22a4336883729061f4481c93b9052e4f4c19e8283887616d4141443b969e1c9c5a4433d804a1b6419e85570be245dca63843b05824f0221dc43b22e621044ec93bf067e23b435b8b3688774f041c98674886f20e433b8db2873b1f0c25842b58d9e2fcc1c0841709b638dc9d093a6845f003c7c28f37001e0ad427041a392ee16aa08bc13b1f0904463c487f6814b1b1c388408ba79e2c9a041c22f014a00d45cf8957022e068c04187cb048e3dcc44c91b70116101445f91bb073a206c08894ca873b136c3e58035147e2f942fe8f250266387c823411189b61f2c039875925ca4d1c4c48571239a1612045c117014a08bc0d1808301161f2c4ab824711323dcc21d84db006a2e7c08886c9143a1d648228fe129ad0446052822f0346020c08b808b0222255c3e58247113222ac5d1424789b6205440b8a1d0eb228fc00a82468223045c052822f0346020c04584db0f9601cc01a8b9f12ae2fcc3678e37291a28743ac93a1086e262402992e71081022e3e591971ee6227c40a881725ca22fa041c035034608bc0528957022e020c08888390702022c202865b217a2ec41199501181221a434a839d0c221c8c5de8c850c262b1234ad24b0666225a309c35d01da353a1ced40706b2135c644408b822e255c0528111070220e401a81a3045e184c1ec91b722b6105c4eb89cb133e5084007887508ce045442483930116310434482c9066650ba088c035022e255c5cf80a50d2a020c36487210e960e742048110873b00d45cf80a501061a5408b89570d921c843a5865b1c910e6e1cd92ef07391d2e58784ff89fe2102390c83717e61f14a674695806a2e7c34a8a328d83335458a4695814a08bc0d180830d92255c08b88370f8a226445f87732846)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2be408e8b5c8617212c69a89e713d2260c65189a710824b8c19c834519ca31544fa8af30aae28447cc80e1061623b478a86c5118227ec68a4313806a2b920bbc17702ea0c4a220d14d0106110400444378c5215a41e1843710e6205436586f127e6355c7ce444188821c8c5878da50b6217344788ac0888315a43638437096a110457391130b9a545a220c5690882210225ac6290ad22eaa220c339068a2abc2e69112886f18a42b483c326be21cc249848b1dfa44743798c5123523e7428a8135059a3e2a20cc5b11b49020ea63841901062e8a20cc0090c4622cc648843708822c4c5a7841916bd110600484370c4622cc648872716922d648f38f58886f22cc31193748107002404194b10c9600d40128727170e2e045868b73169234d42df89e713d2269c42091e707860ccc651898316922dcc2df8b871702212c5098a550c96396c5ac9131252e12642ab8f99092e038418588ed1e2a1acc362871113f63d049be4083810615a43148b13086e2de47698b5e886f0d1419c8ac51ff22bea041c6290ad21c9c5e98b0d068a479c7fc8abe8013020c004843717162e5c5898bd50b62369475c4437810600244148723161e2ce419f8437118610ee5ad8f59169510de01a88bd1812438c44b8b4a81072e8c004c0090d8e10dc5cb8b3d1626020c19f824b84962d3a21bc0090d8e10dc58a8b3f067e2d847ac8b510ad221042d89042886f002436380830e5a2b44566833f05690b8659885b5165d0ad65698f5915a908be4f68840810700d42b490e30c5222f434d91072402124c88e813529c900260048c1f00121c9c041421f962e034e5a089ed19a9020e59b8b0d16920aa45ac406796e62cdc58685111691002600494c7006a4804033869b1179019e3148f2a8013019ca63861f0ad2020c9b9800910de4604a5990a30b962fc45ce40838cde19ac30f8569006a441c34d8efd223a3b2c7fd8483091a469c851871510e60994137838524e644e2033d4c7006a22f425a403580ce020c336822f006a01d43e5843b048e226201ac067045e0b84041866d0ab6034c01a9419211900d6041866d056a542410f8035169e2d7c58984ff1ad63f1c2048815102e206469984410833047457d40d380ce08bc17080d3043f020c33688391cbe10dc44c87b509fd034e041866d0ab6034c01a821f0f6a226479d889f102a107497687e3083110763bc8a570fe9087e5a78b5f1716184c58940d3856a020c33680d30f6a226479d881528d6087a170c067045e00d4041866d0ab614ec2c2841d0fb60b842e08815102e206469995090bce224c33b867d08821c8c5878af7067225da220c0830cda4bb40da95090ab600d4714844d0896099c12f826b08820d7c8a98bf7244603540cc467780ce08bc01a80830cda156c71f467583fa1bda2f3c0830cda00d43ed855b0a761614170950926f619f22e0c035010619b43ed855b0a7616141708ddb1f8e19f22c2ce5f135d14ee21280830cda156c3ed803505c2397c21b867c883b1f6c06982b5810619b49bf841d0cee227415a853b09fd156e41b8d948a77020c336933d083a19dc3e2889d0cfa0ad60418623267a4edc8ae422f810600d445488ad045e45445a7422f8e46019c1178083115222b445282b516b600d45a58067045e10ec041866d115a01d403987cb048e3dcc20c88a91eb24d9429d8ba2856b01d421d8073010619b43e582471ee6106488b82b48a7710ec041866d00ea1f2c1238f73236e46ec26d80730d92501c71c8a1d1ba615c437991d50b0910ee26d87cb010619b45e3917d043e17f4993936a845f00d404188ad1152019c336822f10720e0421d8b5f169e2cf43c084ff1eb20d2c1aa8afb09ae2b1227fc01327d910ee0418067045e22b439180830cda0e0419e803516962d6c7ac8e0326c90e063e693b8867b2fcc20a8380845f00d404188ad115208bc60f8083115222b401a82e1977e21d45d8833f12ed092e7ac8b5e845f020c4568035045e2c1c581824b160908be01a808300ce22b445288a901a61a541178d27165d08be01a833f045e0b049d9422f867e020c3368bf307b21b3c3e28837004a08bc1548b1d0d22251c6578e9e845f0cfc041866d17e60f6436787c5004a00d458d843b0d2214ec4a38d5c81a7020c3368a1901a6394c6b58013001e46aa10ec173028e360a033c21d0e42019ca468b8912f653d210ec72100ce523410e8b5b12f642e210ec0830cda1c84033822f043a1f04a28889e843b020c336822f27561c84033948d05c2417c10e87210e7e019c117885722ee523417085c10aae1af4041866d27564f7c0128f5906660ce45dd8e29067a17fc96d91df1f350cf603980830cda156c44c8f3b13824df2170c0830cda4eac01a84ff169508be39f80830cda1c84033948d043a215c8bb8035004a08bc41c8899204e0cf435e855b0bfe47546dc89d91306179c1998bb10aae16d42be857f11da2e8c391847501560b849f88afa8bcf3d645d8455b8a4e14b403980830cda451c9d486ac867b2d2c59c85b520cd08be9c2867480cf1c8419e806716ba255c0418437045e3f1c41b84ad97120dd63928ade845f2c4401a8b4d0b6a0dd2033c75f217e1cfc3af833d0e42019c01a80830cda26bc2568817045e156c3f7840927ae06d49bd8f590666113c3f682af273108be041866d0026) (q (ReplayFast.packedGroup 6 0x210c01285b50c0e3d9c4ec89d31306328c6198c5f0aba3c4414389049c9f3d1c56f4e4d878a408a63bc1bd080631dc31b878b10d5392e1569120953720e46668fc71535353e13c87bb0f82169c6a74e3d837a22c41af83c308a233841578c731b8e389271dc1bd0b9e1ac271cc65f0c2d30a65708acf18522b7a717c6332605362e3678d8a946728cc3884e25878622cc43845e790de179c4364a9b8ce2003a4e5c9cb0c2d252e07592a3153601aa0d1c94b01be068a70ec1970c25384636681fe9c070b34167806a9bd737ac1e483cb18a2380a6f5c8a51bd538060658e009c07371c7cb4e0186b60bfa6fac035114a19026f5c86d10de1e446e34de1818a01aa6eec7910ce936ce3388db29ba714cc3094dbd8ebe0bf26dcc44b08a20a3415949b797e214144db4db38ce6003a6d6d4592692079416cc2d900d536962978195001d368e0d188ee8f6f1edc3dc800e9b3b06240c383309b2b3d5442d4b0380e62c0a6c1c2cb071535f638f8b8c9aef1d4c29687569adb1d4c3ac84fd09bd35ae44c889b1b6a065c0074d6988163d7a6afc07300ea107a6aec38b070a063c21049758a1e25d26abc4130822003a5fec38725ae058402940c7818e01aa1f5c3eb17fa01aa6a9c6c719b21bdc2838fde83834d540e04c3d8ade30f26a8c245269934fe5858a73164134ce35f8eea9a571024203800e9a4f22a440b902893ef127c24184b28f9327dc562429d801e084c85b87c90539348e0c386a89a3f47142d88d152225345e06886350b3534562b6856b00d607ec76c4d0b801e086493a4d0184de080265ec6cf09fa410465e4cf79eca181c68f4ce790320bf2672c3fd070933461fe800e998b15c4037c56f00d501b65648b1716c62d4c1a28f5880d701ac037806d001d32f63a087109963225c5a94caf9e46210264ec12f0bf532462d885b50b7a2d4c5649057247932263df87bd001d32162de918898ef22cc61c844a98cf1b3c3de88ab106e156c802852b24ea433c4434c57804a45648eb47a38d9e1e8a62ac6cf1ce93106456948a983f097c1594c1981a2014a5d4c5c917512fa64e689e48b8b17144204be58c1621825eec1d704312f562ac8f5097a72a0c4198a7a979342047fc4bc3968200d45994bc1a1024dc2143c87b050e21fa5dfc60707b205f422585dd071e263c4ee8f66925b16e434748c5925a231409282309777003c3388e009763141464e4bad882e003a5d5c86f0c723c025cec755180a1fe4238854909bd2e268cb889b0a662272588cdc90b16427a581c07508411c562cb859b0a0e1c5254dca9b0de9220e16583b91605220644187ff11012c0e8568fee9497193c30b4a09879221b24ebc765074e37ea277c4ef0af927462e48c56939b214478d49b78ef61b2450441ed83da15944ca49a9804a0d2c12c411597ce21ca007c00f0229119e4178a7b0cbe3b8a01bc3e3066a0ae43784031870618cc1388f96803718cc2cd400f801e004400980370b62275c0188a4b0b6a12e400d89d10e4e12444db411580260044007884108ce04541a989a888cf004c008800f139a477423349cd8026004400789a9002600440078ea506863cd44e6883b27c1292e0088013001e00dc0188c5714952be63c28d2295cf17243198ba8953b22c471d45618ac21b0c4ca49bf8d062d8456385bb137d295e3188dea947f2d4c3088b9a947b3b1474d4a33a0b61c5a50cc039097928561e18785116221b2500c819258927d616492b8938f01dc2cd496d808e05b436a86fb0a0a118c94d80528dc715ac245859f0d73011c37d44f18a4a4d4a171d285138d05565468035155100166258c35108e15647b3885b0afa09740aa84f111b6233c02288f912da26cc00280bb05c627d435c8994800b001404786e308f927d661a857d09e215742bd88c0939f211c4e749db8caa19344e7cb17006a2c224e5cee913d1271610a8712937f2b1c59f89bf1629270e29585a693834a4458a49bf973644ec3508ca5135f279c4a48ca31bea28024bdc655190220cc34345c19e4200d42e0482987160e140c78f0c8b8320a42e08b4292cf3c7c733920c92af2c8c5958945164d224e7428b14911b39945cd487596ce2dbc3b08b6a905317046f047ef967e181c59747eda8de336a006d019245a00323f1ca2b1cc60e1a1d5c8431b32217c273814b07551e0e425884d16d51e0616b93928ebf07f4029473f9dda2dbc5bd860116a11ae635c86c30ee115ee2bd82bd0ee21c8636289948de30e8c6af4691808e43022d3c1950c25126e46889710aae3c442d38905000a126a33ec9e5110619ee8c888408cef127c24284b68cdb014c6288dd88c2719ec01a867e8bcf142432045858b8216142bf45c18ab2155c5aa45418942150425b45859dda18045b7453b802e03da27fc5270a661aba25ac2b105120a341c244af8dea12bc3fe44418ab22dc221bc3a307c63b6c12c89df127e252446b82e7142a345a20cc94904b10c2e446888f03310b1e1c18f9702d23142041c8af1f9500260418009058e2e5c589873916f20c2c5a785bf1aa10c2e163800901062e5c589843715f60ce420c8840858f020c00482c70e724532163d14d0882020c004872d159a1cb4391830b15ba2e7c01a8e5b252e210436383c306660d147f08aad058e08649be871286172e7c012872d0626192c36d830b169a) (ReplayFast.packedGroup 6 0x2c9c42a8b6a888311045a944f1976221aa271c29905161fd2258cb37164647dc8de83931fd5121e44e8409001d11160de88b508a1069e65c8ad4830b0e7454d411f855a101c2274095942a33846394063920a2b2c1a8833906963aa47538333004a061404a8ad700c62b3c0bd8ad51072101456c80250b7203ac5718d791f1a353a075c55f0c9a215430188dd1aea27644e98ca312ca3df463a85dc80c7025456b890515b22b2c1a8833906963aa4753833314e228c4012836905a20fe456a85b90c9a157c0758f3315c6180c08f898b134627947be868f01b2018c195883915c9047e4238c4b1326217c2ee838f023e0e22075cea71d520fe41998acb06a22ab4168818501d6069c41d92631a920ca40078c89042a49dc16dc4a31b75069e1998ea715960d4455682d11d520fe4075890515b22b542dc809515ae2b7422281a7048a077c16d41a79d523a9c1fc8095030a24145658351155a0ccc0d39276888b0a4412182db864e2a2c56f80d915ca21443d48466834f2b7456c8ad715aa16e410d8327151603640768ae50cf2003c4268547093a119c3cf87a90a6a136456f40eb802a03ac0d34095920a2b2c1a88aad1d523a9c1998025006a05ec56782d107f2025400a80eb192a069e193832b0522394a04ac905006a3a9c7548025159605ec56783f906660b440c28649012a440c1c281350276283422282db090e498c0d382af0472003c644927709e21fda243c2d1211a1bf42588485065237bc035444587f20b4496b8e1f0f2a2b6c0d383f78e3e2b720d3c83b24c60ca410a8248812b19244828ad9006a2b947538ea9004a2b2c0bd8acf06a22b5432a85b9030a0ce41c783b121520ecc57186bb0ad202540d38dfb13a6277461989a71a421a4c3cf8537039213f43ca85f50a2a4234309883b20e6446a0e4c7f7088a1fca0d3c75b034e135427c84d115be01ac3b08adb0d9a1bd20d3c75b0ad200d42fa85fb0a2a19fc292853306f6142c3aa849302eb2b7c3b08ada812b009456583510672241456c803515ca3a9c754817b159e0fe456a85b9071e0ecc57186bb0ad2210c85484e3075e192432a834b13e229c4518806313ce27946518c4b1bf6385c3ad809511b6233c48d81a702e205d42d48563039249dc26892bf090e4d2c33f4095871e00d45728dfb0eb6210c4eb87af15be2b6c26a86c92505018e42186551a423204143817907ee2564483891d00c6069c28e8dcf1946025235dc84315aa19545388a3115a63d0c308885f13b2274c35d89dc8c93241456c803515ca3a9c7548025159605ec567835115aa19542dc8185067229c451885ff177e2b8c4218649071e42a442f862713b2274c4ee8ad31e861aee4c18ca31866317c4d3855d1e220a1c35d868e8c933aa44828025006a05ec5678ea705a20fe45fe9103070a17ac50686490a0a1bf4846907323c919267548ea7120a0094565803502f62b3c1fc82d1070a2834881813517fa06145df8ae30bfe2b64572833315aa19542dc864900a64cbc157823915be111c93b819b0d1e268c4d08c4b1866366c9fd8adb15ba1b1c63bc48b0df52ff6284804717f92efe458911e85b7379c9429276830b24141998ea71d522b2c1a88aad030a00d40128bbf02f62b3c1688ae10e462b7441d92631a923f04194800f01d60854839872728a62b6a0c2c02515962efc5708185103a0b4416a82d305b61c9c56d84851d85061656c8ad715aa19342dc802515962efc5708c77134a39945718e6d02f62b3c1d981849cdb229c41c8d791a92399e6e9889a830b2b5c32685b912b62f4c0cd81850d1e029c04d85ff0c02402c5694e6593b2269430188470d1e217c6ba819b071e2f4c5674c778b7200946518f7d0e46036456e883b06552416565835106723aa47538333120a22d45708c77107624e263bc02515963aa41998ea706a20ce448288b315c622d457088ad15ca024c5678bbf155a0b440de8bd3071e0ebc85483b11a923f0419480eb18ee05047328adf1c0e274c6198d350c96513403582151271399673282d11212480a732d1d50a8619ac731c5cf0d5131de1c681df0522086c9089277001e1b3c87c947e97a70b442238bd304be0e125e9c2d105660a241c24905955a06f45658025120a2efc227844b004a2efc13482b31e322f4c572883911352f4e0128bbf15c2024c56782d124c624e25dfc40507f22b940498ace920b2ab40de8e4b1cc224142e59057055e114422780470806003c2a492890d5d241655681bd1cc2393457185ff1c9600945698c77001e152448280d915aa2f4c028804d055e191c228844f006a0e3c02383d915ca2efc3b54bd38b6a393457191d515ae2f4c225838f02da3d9c1ea89d9194629ec24c8ae50c961f0486a4bd387b210145e98ae49c9b39346e34905955a06f473085ff15962b8c482844b08a20f6420283f9055e2b9456791d51aea2b5c4e98c3315062b52482cae3155a06f47258c77001e152473085ff004a0e3c023890507b2101421a8ae522be2efe3cf8fec920b05b41c78ae3155a06f45658a711462113c13491d507aa2b5c7e08559108e3d9c41c89d315aa2b9461989050cbe2efc5414c77955a39840de8acb14e228c40b8840301da31dc225844f15c60e3c0b6826907aa47547e08ad710722b544828ae49cc3173c8fe4e539076086a482c65f0abe))) (q (ReplayFast.packedGroup 6 0x126c5a885bf1845126e16f8db709224b0216fc03500de00943b9801123ae05ec0549248849705ec574424194be3a945674011918600d4012877300de1dfc3be824100224fdc123cae106a60d0c1ab8b3d162627d45624011802204e2120c0110ee6092c4bb8e3e842704cc03541c39fc2378417f41af901a395c59540a98e5a2b3a008c77300de1b2405488c30386136c3a38741035e0042040caaf01262aca008c011042600d401293d3103220ec0f381fb010106be0e1874101521dfc8ea8db70d9206bc337903d102e4f4c0eb8cd90e22129c25486a8838702a43bf91d500de1b240e182410eb2266416f80730cd6091c88b42df802249149e9424181521f1c90d801083870904a3440a9918602a20c0c56909ba122c5e040a9815205e694e806a81531dfc6db877b0ee601bc3be875b0d9204cc8ea85710bee19bc01a80250302206441d81c3018a02a407a81b9257205bc4b3838f176e19bc325803502f232a411741c3804a02020c0c035004a15c447d8821059e02068e390c71d4e3d62037c0350ee63a8c33d806f0cde19ac6db81350efe4754007808109ba0b6412186c90e82324c034877d1b5a42a41c7912d1ad217bc0128d8d0ef61dcc32588b9172e2bf458a8b3f174a05e4054806b22d607a40e189d682f32d8407a8f5916a2172c7654081987e45d42fd406f90561a5401a877b0ee6363433d864b1b6e1df43ad80250b2202040378ca91d4501be01280350c9604d43ad838f1aa202640379191108621fc4f28c4b1b323afc99489c080df00943258135006a1d6c96c806f246e4d44421887f0bfe32aa040c7731b6e36343bd8035116e20ac09a83d901020e3c1c483870e8e207c16885fb01320ccc3438ba681031dcc6c6867b0c961dec01a869510561644012875b02f2274c4ee8c33134e020457d8aff15e6210c30885bf030221ea0bcc85d1bf6218c51f837681031dcc3be8db70cf6192c3bd80350d2a20ac2c881450eb602040bc8b990e462e3a0bcc025108637ec4e98c3310f605e416f8c0882f30d2c19c8f1726624182040c64b02f237ec4ec89d313ba328c61989a7010105e601a89ed1d4a2b92040ca6b004a210c43d8287010229845bc925f0b7e489c347872902f234da040cc490f4a020430885bf03031f7c34640818dfe29ac0128a51173e2f145ab80810672060424d4c3fa4de43fc5e348b98eb613743a382d9071a0e2c1ec838f195120ae33d8db7026a1dfc41546959b1a1dec33d8db7026a1dfc3be8b7b0d2a2d44415c569210217ec71a84dd0e8e0b6470e838c8d2b2bf409a882b162a4b6459f834b233501be09a82d11ad2003c711840d02da0e343a38c9d1ff601ba33dcd8d1b6e04d401a877f0efa1dec3ad92d51af249bc6a883d9071e42a40b685f909b64b3445c867b0d2922e66db81351af235440b680350ef61dcc3be90a9117205946c686ab0b62532a33dcb9f0cf600946548c3f13b535e66db8135187a0b643bf877b07d635e4035804702d615c480f4d8d9b6e04d43bf877d1fc6366c6a887471b1a17f461e857100d536363bf8d9b0e8636dc09a877d1fc635441659349006a388c007917d1b1a4d442978c9f261e47345ee86431079366e36490352645363636482cb006a45f47ba8c9f0efa36dc7f193191c5a05ac9be831d160535e61f5917d09b617f40b0813d00a6132c0354c5f8aae16d462f42d985ae0b626a7c5cd20f1346624294a8999f06f47314a11801e1f1c04349a186ae2b82496c3571081220e0b58dc90c5203241308882851720e4194828b15351a1e284844b0892059c13580528b0b400c284886c83c7205440e832d03c63dc2172c94b1ee103ae07585b910820ccc6678b1305ca0b241e18ae11c020bf4395872517062e2c36381fd0cd90b962dc819b95f63a9457040eb8b9a2d3c2dc8683084a009407c8b97033600d45b685850c9a262c788884101b20ccc6678b131072321c62d80eb15f5066e34185cd24be33ac5cb914f169e16e401280f9154229845cc9137116e21041998ccf16261a1c4bf89d3134215fc42f892d01560b941c7819b15f63464182870388960a3486d46879866328462f8d2110fe0a1c3438a1103021c0c24d4d03819e400c1af90c11ed63722285c78f092618ec2854ceb972e211c826803516d932e6067919281d703ac594441988323e8264ac86f0c7a3c02647c5a51951018602f80610f6131d61ff844a8b0b2d3c5b68b9716f2180c5508a61143e30d40028584989f323c1734bbf832e0dfa5d8cc371a05256640e8d8d12b12e766448642937f26fc5bd49db9616276c5834b1f8ad22c7c2fe919522112c7e2b8801700e65352551c451089206247d149598da21b4c03547d382d209b417d83cc8f0739a44ac8b9281430b44207899f113614cc9d687d30d3e0a5422e838d077a02840a044378f062e544288b70868f0ae41a38831086d275e15c83e3219925664288b6e923b1f2c3e6800e920f193c6f44905906e313a46ec4c521391ebe3678f8f0f8a156c0cb861317122a8c2978d2e8f532b5c2ac8ad28e7b0144026864126811aee131826917391a4e67586331b4e006a33fc07300e21f6210ccecd04320e745d64649959e0aec56545a98e7a2b6229bc0a900d508667c68db31efd0796321871103c60862077c1611f3e0e1c0f28248806703bc0194525963e) (q (ReplayFast.packedGroup 6 0x2b0c62b8d36849b34b4064824d01820d6c517424d98c60c7c3988d2d019234dc42b82db02ea20ec3ad8c490c860cac198835d042e0f3c00787090aa2173c0d984b3097604347ac872b1956035c2468537032204ac35786a900a622a42ff824d111a0a7c2584709a4d62f843b746438a4a34dc631885707b2100438492550ede190c20b888d105e32040bd89e51896255a321cc8900d2190a398c0c910761cc4a19832a8e6334b4064883b0e620cc410b882b001d1cc618c840d17391a56064831f1a6e215c16d817518c620ec3ad8d471ad2154434a835b06ba312438489e30662022410b870f001e1fcc3fb88a9053e0ac4446913504be09a41fa813707110fd6012872b24d60e8c5c08a5514262a5459191f709621d8c12c82bb07ea24fc866895f1c1a15841d0470998c6173c2a8875b0e6210343844731991240cc007470987b249ac62483a3004a215c0ba81b3032e105c354888d0bfe47047f689d30e56253c5c08b230e624b8234ac85718c603246b485cf0aa20c7c16d817510761d6c195832d08021c3c38480690d2a1fdc5df81b3081a223414f86a90bfe1cac2584d699a6e16ee42b82db0b75351e5618cf59a6e215c62bc2db1ae10c7e69b885705b6318c18f84a1093e315c6b88ac298af20ec076947925d516ee769876e863f215c16d831f01da00e45618d3718c616ec4e8897b9eb232aa2ddc76f0b76210218fcc631a5a20ec3ad8c890e22190c6dd881d12f6085c18f832525d6491c6df800f007248446248bc90a8e12ec2d88c57244e49aa62bc8b504f2315a62ac8ab25a1119e3cf846698871d6c6318721036a22d462187fd0d620abc82b4c438aa2318a390c8b519123e0c3904c2d881243da390cc89001e0ab43fa42c385861c825bbcc890fed1dbe5bb8b72887f10fc5c0876f143510fe3b2876128790b6e2b381750686224c6168cf5087e1d7462a82c9211a20ec6a4833324c6003c6448c430652085416d92ea887f1d748468c2d0ace05d41a1889318aa33d4164883b1a9232243ad90fd179231542b381750686224c67a908d107643f43ae8c2d05923524644875b087e39425bbc76116ed19a63348d889a6f2d743b08b5899eb159c0ba834f189132ae5a68761169110062008403001d329e16492fa98ab49440ba8c5506a62cda62ac1750ec24bc2624d28715e930b6958817506ae2b0e5618761157d308e45a8e29089611240dd8c1d855e014a604cdb3113d2f262a387f291d322ac3dd83ff11d1138e41b87bb1ba222ac9e984e317b906365e4818d00292f26923818d02812f1640a8ece978322b467a4bbb953e47bc6d94b578f12322a558cd970651060e19c82b903050fce01283f293530f8c4d44a9b8cca0f9c43f47af892e375a1f0cf8f080a1eba0cec3e1033a10c2531c19301e1275e72c806a935f075c0ff49278922507c2a98c8b0dfa014470848098d9601aa348cc950d223f32350c6a1194e16ec32a89ae8a4b275c29246bb965606bc01a8a5a8c6f20e4493451f806a1dd43da8d930c72371c31b86bb17550a3e6508c33051e2024707427d8a3e09f447349699c060c0a23ec47d12d214fa52fce7b03f6035a51fc5b51639086641c821893eb0d4c56749ed87ce37324eece2b1641001661a80051ec9275e01a917893830afc05882ea924f22940c08e5f1b662272016c927005925ee36886d32445160e23e858292ef22b471d44198b96166c16a80c2866b0cd420c467d804a19f2050c0350141242641a8d4691f721dc82945b38b6625ea01bc831006d0b8e01a82e2917300945584863a2c249c23c9c1910f25200641888008caf380c9f4428f906a195a04ec28f013920ae09b947a901b33148d64133859a04ca3efc2c91c011e963d98c548e8715a45e440838c66020a394c82f1f690b1e31982c68e070b446b4456d8f8a307216ac56b1e59035e2b582d481930b4c06b406b819201aa098c13100d504ae095806a826f04dc03540bf817e01aa061c0c300d50306060806a827b04f403540a7814e01aa04fc09f00d50b562b6806a8137026c03540d785aa01aa051c0a300d50226044806a802f005c06b4143802e050a0a0c017028103ce00b80f2802b00540a040f1802a03c207bc01501ed1a5620b80688d0f2b5c3038ad28cf71fbc59945ef8b86210218bc025062d067e300819e870301d403886130701164e4568e5f153512a60668635095115c606686350b9612a624885a081c71984071849889372d444238b4485bf0b6464f415b82ca056c6a842cfa8ea2e6a123c12d24dd060672f8417177504ce0fd81e68207298c72a806a818b1c0c228401185be1b2406282c90022263441d85710ade01ac0fd821503ce1d0c9e9401180220b7c0c087730efe1df408140c585be00440c080c48207210409c8246818b031416f8035107a040ca698fe082071b2416f8d87002201bc01a877f0ee601ac26e81331212397472d8102818b126c16f8011018a06065cf849125d1031601a8773018a3a8a0bcc011006a2df416f806f0efe36dc3bd85ff147e15a40c092c101a2434c37985930b35031603780c525b62102062c77310820ccc254834305be00447f080c513a630cc0d38ad8826715bc85740c585be00d43bd806f035e36dc3ad885d10b60e3c2ff817902660b3c062935502dd12a66168b1289371dec0088b7b162a) (ReplayFast.packedGroup 6 0x184c116852b0ea920fea398bbe8dd3017c094434d8d9e1a5203fc6e91a1d01ee03d807f0caa16e463d8d2082ab24f401f803b00ae016401e805502aa50f49c68a7082ab009441f8155015e0d34542883f11862a3241fc83f0abe2a2241fcc4b152e009442482bb132a1acc3ad883f069e29c241fc93d1e9e301a1a6cc4b1aea0d3453846e58dca20fa1a6cc4b0c0e055454b802500ae015401d8951127a21241cc82bb069e008c17492e1192e02c42bc8129132a24544988254816712442e4859d0b42206c2ff88750df502b61a683990576301c0f48c65015a07c40598f31148a29543928ed914b12f0e01a8a4c96fb0ab445a81bd088a113c023882490470144026864685cb00d41728ae510462df45e188970e4a3b245a94bc3806a3a8c5be82e50f2a18ac658482385ca00d430f822e85e30b641c542e585ca00d49618afe85cb0ccc01a8bc3207e208c0fe8c1315ca0d0c1ab8c4918ae2c5c564804705e2141437a88150d8e0b92411c823060a011c37b4bc382d600d462181fb03fa014c57285090a0a0d5c5648bc30de9310e199803518b2310c17e4c59806a011c37b86cb0d9a030437e8ac90a0a0d547148b4098af0ccc01a8c491fc6011c714907710461bda624c33305fe310e1648b1706862b92406ccc5101a3bf42fd44b58b9a12d2616c2c92291304637a92130f3130367918be1968221045e2c35315c92f0e36580c0973b0344628465194be12441e4859f07ea03446288c5910e1067e328819e969b2d3484d8c94969b30444354b27919e237c48a88c908aa177a575ccc502da05a464e84dd0a6d2b0e41d926324a60caa527c61f027619bc676497b818616724b1c0190dae20a24aec26d02d2014a3dcc7b90ea608dc895495796d6181c5a649378a96246624784bc91bb262403a89c891271b24a0a877b28061bd44e4848f090a01d44c48828911b0b249408e0283f307e40294397819e0e5a43ac75b10c121666028d5090531d4c3ab852d09bd0a5e1c288291aba0a5c389440b870a1034205800e9013014428494388fb301d403886808f4f01d4038861329051dbe06085368edb207436986d100d636fa3b0c97f194229ea398cdc9008e09ac55147099666180c59f46e38dea0f046db46958f661d4a333c667269217dc2fd852b001d199e09d8c0c8c870e9c6f8880e8ac7207c2cb44b586be293a1e7ca9b11ce002c3d34397879e07f41cb859d05fe122c70143cf86020f3c18244b18c9a19545e1443f817a000ca074431a8da406c3fb43cf903a1b8c70143c99b920f241e743f58d9a20221e7c63d1b9231440fe83cf0606207463b8e02879f37240fe863d18a2165437d93b510110196028878f00c90e966d98f05001d0cee5658aaf15d62254576872b15ea53342de936d00ee326218bc26507110c4630688de85670a6c8f042a78abe0a12150c89b113210446d94285906a359a126caf716d22d2c2bb8ac08413405c604419d836a112c22783bf0565016e02d908c800b181c00241778a621f620bac35b1f7d054e7fe885e80bb183470a405b90ae09344498c630c8649ac258876f00b622343dd883702a20fd41ed864324d6318c258876f10ae016c44687bb106e05441fa8393049a224c160803510ea1e0c19f802500ba25844af89491896254483e836d0bae0c4202ed26b0ede0cfc02e4151915236d46d9889880bb318c454875b0fea1fcc14f85491d3635ac1fa405b89621dbc321926b10ae0934449833f004a318c3ad884324f2016c66a855100ba2b0c69b85b51956054c3cf87f7053e05444b0895d129230cc6528a830b4a21d468992dd1891054e1d280251c8a3fb44f5815312c50176321926b049a215c449833f02ed016e321824d24f249ac42b8893067e016c4f588d700ba05d40bbcd711a6d05d602f84b1196e190c9358857049a224c19f9315079e0cec4638919035210c4150817480bb318c02e8171191232dc321926b049a49e442b8893067e016c4f588d7262a0f3c19d88c71232279c4a484b10ede00943ad85510fee0a7c0ce84311d3610b49bb817707ea0e3c18b82b7040e422c00782ab0969017665b864324d6093493c885711260cfc02d89eb11ae4c541e7833b118e24dc48c88db13ce33544f289931292210c258876f18c61f6c21f805d1a6e16d42de866719562b0c0d48431085e4414153885918921cac10492dd1702158c43a88dd0bb5016e321824d24f2210c01283cf18d2016c02a8057087d016e321824d24d6215c4498cd50c86093493c926b1086009463483cf00b610fc4f68d3680b7190c12692791c8a49ac42b889309621dbc0128cb700b60a1419a8c491a6e16d42de8a8319562b0c96e88748963190c9358857049a224c2588cd48c8735a442b82db108216c46218d370b6a32aa2ddc673185912c62dc8d36883f04ec5f143f5964e1d8459143cf8eda1d8c5c0431f905e382a126c83b18c61d6c42b82db1a6e0c7c126807300ea1ef45e48cc70942151c6978dbb10361fdc2dd8721115249ac158913504ce0f3c4f28c4b1eb235c46558ac3018632e482c8f8718910f3e89a8857111a0a7c044881d05b605d41e7841f07ea2f146248d7106b62b0a1e7c2b104d2097ca27838b07b204f45418874849b093442b8d3705b633d45618ed30ede215c6318d3705b615442e789f712f5093634a8857049a)))) (q (q (ReplayFast.packedGroup 6 0x21241cc80450fb6217c54b84f30cb2381c0aa8951127a0aec7b3860d16a6280c52288cf11c6237c01288f912662f6c02f8da105da01fe1a8843e80bf312c424839910be183454b84f302aa254415d893104a501160aa8951127a312c424839910ae0aec01a8209039e2a5c42f84f3004a0dbc4c08c0705d2383412d88cf11c624544918933008a19ec03f8e0704fe023402f837d0251017e02f83dd08ae4b8203fcb6d1ece2d3a022c93d0576312c03f8209039e0dbc4c088490732217c7068155152e13cc603825b008a26cc46f80250d0615d471983db14c22cf419081ed0ee10f6e62588490732073c42f893d00fe0dbc70681550576260454b84f3180e096c34185751c66238c4998923004a2544703827f06fb175c1b6c9950e5a1b9213fc84907320aec1b6920904fe115a1b7c2dd1d51094e4138994839f01fc4568209006a05544c98951127a312c4248399057600941ed88751302301c1be8db3095633342ad8673102a15ec5308b6d16262e2c5af8d330abe26540e786b517060dbc3e5889f07b230c49708c970eb6094c5f2880286df2db42af8a6103d2212400781b50e1221843ad825b0df623144e48757045a0dac1b783e91006197426085da8e1317fc30386ab0b922d3a339c8ad14163f1c3e5800e8af724f415d89811092312c32c81550732217c54b84f31c1a01144ce807f0d0600d42bd861d161204745aa457b9092312c32c839910be2a5c2798155127a0aec4c08e0d11c624cc46788f90bfe0ba405589511ece10fc07c88410b6216f44e391c4895701fc49e839905762124625820907b621d417480ab180e07a401a917310be02cc4ab437d927a0e6415d8849189608241ed887505d2260401a815512a20df45c88b6b152e217c32c8f6709e6383446788e311f224cc21f8d7116b90df6203807507322124625807f041221d4456803510ae1f347c78ddb102a205c42f837d0c0e40b43918b6c86fb082401a8951189621241cc82bb152e217c3ad85ff18862724659837d169e1d9c5a443db8412312c1cc8e07095600d410483991896381c5b68a61143e009449e8c0706430554625884907322a5c42f860d06421d2a104c03502aa24f4625884907320aec3ed8a9710be1d6c27982090e121d9401288751302301c1748e0d0e9601144d983db0af619cc5268f67148919ce42482bb06422d142bc80b10c873b5c4ca457b8eca13cc42480010af60c842bc8b4487b701fc6258a970eb60824384887518ae02b66258a970aea00943b28399128a212442f85ff09e61a0c0aa893d0576260460382e91c1a38cc055874b154e166c49085cb0642000451680ad03e90c86279815512a221241cc82bb177e24c44ca411f823e36ca104c32118b2312c424839910be2a5c279807f11521f6c0aa8951127a0aec012834b1a1e26544c082e91c1a190c7dc81cf0d66237c7dd8f690d861cd41b5836f07b20f6c04688c914b228e441b87bb04110c8662c8c4b10920e6442f8a9709e61d6c03f88a9006a05544a882bb13fe29045998025132a1acc6318bbf16761d4c1168321271e0daa190c2bb073221244a8807f1152312c54b875b18b20094631815510be13cc4ff8a41006a2ccc4ca8bbf1676310c42b867b0bfe19c46d986730642397c4e480d7174a32ca5dfc8490d8a1d945df4c638f6a1eec59d8f691671316601a8c591666157c5984c59989621241cc885f152e13cc03f868302aa254449e82bb18b20d2c687898105d2383412d85791c66237c522893098b315d403f8683189621241cc885f152e13cc0aa8951127a0aec1a58d0f1302383412d8e3311be157c524893098af3ce406b4c498d6600944ca4a0b913622642038db28e1324f4505870917024e3456f470980fe22a44a887b518621c246044c3187b2101c9708db3045a3f6c44c4a0b927a0e6450581e9182721d46d04bd78d921ed43a94a0b80fe22a45058409080e003c2a48a0f8f821fca505c07f1152282c37b88151139282e03f8db30e1315448f740918a56272437d407f80fe00d40aa893d189621241cc885705762a5c42f875b0e7e2f5c0128a0f14162d9470b87090e9623dc43a8c0705d207a46e88b691ed22d942ba80911c5602f2384cc4b109200d45078b651c2e0e6442f807f17ae215c39f82dd16d6304c38486c91416312c424839910be2a5c279875b02aa254449e82bb180e0ba41be825b0122124c24588db1052243c9194c1380fe00d462588490732217c5078b651c2e282c0128a9709e6055449e82bb132a21d46038643104e1cb47dd4a0f806a312c424839910be01fc5eb82dd0e120e641b48c4b1862283c528884910be18340128a9709e61d6c0aa8951127a0aec60381e904b6237c49889950d661bda5dfc951154e1cd460949318bae15940e6920890eb0b74384c34f00c501fe01a893d189621241cc885712622efc5b28a9710be21d4455807f0e1121d601a89310db6312c5df8b65152e016c3da88490732217c70285ff0eb6254415d8c4318920f64970822d0ea6205443a4c49806a226c44f8817107214ac58489c9067232ca621c7550ea208b440a8d5906d5304e401836e977f24f4625839906d230c49c68ad883db009449e884907320aec1a58d0f1f7207b2498cc4b07320da454b876716f230c45b6482784b6209c37248759132226c1ec819725c2) (q (ReplayFast.packedGroup 6 0xfc02a805700b200ec0ab806d102e20ec53c8a8906863b4c5488c99046101b6036825503ea1b1c38887bb15522a2403d8255040a01b40fa86c70e2e1c443cf87bf03ae1eec5548bdd007a016401f80570076015450d884b1512081c3de8a8503d201e432f8a8d198a208203cc5b5004a01f403c887b13ce24a4651822b09323a94199835301b229d46538a8084ab07d45448255102e20ec53c83431eb22a146a78c9905c7294c420425585ca3c1c3ca86c709222a2424f806d00f62aa47ff81d71d86378406b859d05c6361203dc07b0b9a095203dcf070f2a1b1c6468aa52226035c0fd81d714ea4f4c1a7879f1ae201ec53684a915210b9624f86c700da2a2454282e506c229d2172d42b03fa07ec0298de11eb20b8e199835305fe0f04540406d8e562a5403681ed94ea0d3c66c849103d909fe3968aa1007a016401f80570076015423c815684b73db4a0b406d807a00fc02a805700b200ec0ab806d29a6354a036c25b066601b4180425b84b601b60368a8884b701f4396872b15422a543638d1f1aa61bdca15835f06b61d6c3c291b3150229e45528a3d14f9094e71486312165081612982050d9e1cb43958aa1152a1dcc446942b02f24ae45448255982e29b2129c6cf15020d4c3958a950e5a2a843b98c8b03d908c67ac8a84840b07d4102872b1dfe2a52102c6cf141a08c4102826f0e5a1a5455042098d9e0822118ca0d0d9e1cb455082098ee61a520fac72d154107b65428f59151107aea0a8893258e4bd20e7c6cf0f661dd43a987510fea1fcc20e828909ee0ac461c8a9c839b098c6e341578e5650f2097c4830b3901b62de85b5150a033c53640239d4602cc8b286cf0f661d4c0118a0d0dee3a02011d1650d9e02cc3d9875109aa1d4c71b8155250a008c7018e29025e01341578f13046e331400792172362541c0ca866f031614dc0ab844701820d64036412fa2ca1b3c05987b30ea60554942912b025e378474081ad83b21bda097c7b30d9e44ac3a884d51c524a147018e37025e4cac662821302de17dc29b81bb0b4d04be0298e29025e06b40b741798d9219d20b8c2c91fe1055e59680250d9e1ecc0bd87530f723c4c9938e29131201ac88c415585ca3a020a6c35f0889008e01180b380223a02011c0231d4502b636a84dd250a478c8ea40239d020b9495b9447250a008c88082d909aa0ff4997405f8b92205c638404580a6415c637402394de0b8a001c7950f1248ea000c84907320aec16e8c4b127a011410481e90002009457292c302f64e341748b870156000c787814c8007017c49e83990576011400092c305d202ac572938d170e08240f58ef305ba00940bd8003173229a400f81e902aa264c6258849004602b446f8565132a02cc4308607029902ce5df8fba815b174c45a92c305d202ac16e860b10c2139c0598b53088247642ed864b2609008e49e83990576011400092c305d202ac572938d170e0b74012817b00062e6410481e918962124056802310c218640a6c0b316a5008e3b18023172902b60228001127a2b949c68b8707320aec10481eb1de60094534801f03d20554625884911b602b4430875b0dee2d8c35994fc815b082400f893d008a00045728ef302aa233c48a88e31266236c9c68b8700062e645b8805f05ba00940bd868307320aec96182e903d629a44a888491c663bbc05889950742073435f8b9504622e3c0bc812902e21c8202fc2dd008a0004012817b0d0624f41cc82bb25860ba41048ae503d63bcc9c68a69003e000c0aa8c4b10922d0454b885f09e6055c4678fbb13360c8402f861d0d86506a04bc4750b4101fe2e48fbc80bf082400f8c4b152e21241cc885f09e6096c0aa88db008a0aec16e8321132a05ec777814c80030004a0940238ee63c9a000c683127a312c424839910be008c02f8e0d0001017e16e80628003009442482bb02aa082400f8c4b0732217c54b84f3104e26542aa825b11c624cc3418951127a0ba42bc8e3300be175c0008a45015a08c2011c20918962a5c12d88490732217c2798025003e000c0aa8951127a0aec9c68023069e325c1748e0d1f7601fc2bc809680bf08246258a9704b621241cc885f09e6007c0aa805f0621073600e86190af2190c46f417d8b9e046204bc5d71c6501fe6258a9712a2212415d899500461cd4970400382aa254449e8c4b10920e6415d8a9710be381c32c84f3000615d404b860d02fa3684176801d119e238c47c893300fd05f6012809712a2312c1cc8e071092196442f8a9709e60554306801f11c624cc13f85d712460aec1b64097800615d462588490732011442f8a9709e619640aa893d05ba0094104801f012e0d3c0bd8e0d029b1a0c71940978412312c54b876710920e6442f80250cb2381c4a880968007073c62580450fb62a5c3b388490cb20e64703885f12a20094104800316a62f6c04bc097029a482413f81cd1e5e24ba04bc01f18962a5c3b388490732217c27986591c0e05544a882bb119e238c4138915124624cc4ca81f504fe025c0f640038412007c0128c4b152e1d9c424839910be13cc32c8e0702aa254449e82bb1ae60e6c471890f1256248c13f817d05d20d3c0fa800303db0734918417d989621246b9839910be2a5c4a882bb0af202c44ca812902fa07b2104c399127a304a0f6d2e1192e1ba412a41cf9896) (ReplayFast.packedGroup 6 0x52e2a88ae1111a24e2087c81d0dea00446084005959a00bc5698cf1000901fe01d8ae3108e2b844f889e713ca260c625899310be216c3b485dd0bb609740a58f930756237c400812511ee25ac22f80bb0b05015e3ad84bf0ea90016566805700fe083c0028ae300560d7c17e81f719c2014c66480ab15b600bc56989f10e4e42345708ad51e861e2c71e8cd71a4a07fc0878ad91d422b9421b897f051e096a002c20f00fe2b6c02b8acd005e0b94002898b13ca1c9c570828d061a2b5a146cad315b61c9c570828d006a0c244218ae4861b2b5436991cf03ae3ffc5728a7b061a2a0a184cadb0e4e2b8401a8ae5061236644e9802b15a627c40128ad51e8619a412d864b0caa4c1c56c430995b61c9c5708ad3004a016c37386dd22523d0c56782c11e99001656d8ad3159a03e40128c4b000a00d4572884306121c9c42d8ae100b644a47a18a25159d0c2656d8ad30bfe184456c81bd0b9e3ef448142e587ee2b6a002c03b00562b4c4f8802515ae1c9c002420f80ae0d7c10782fe829b173c0a68551153e0ab494a420f818202ac03f8adb00ae2b340178ad306be009417e900f04023404133820f15ba1b4424f82e5006a2fdc5728adf0d6e212c3938ae1029a335c56c8ad515c60b6c7c0830913c10b960158adb15a62b344f88ad70f52043c4bf8ca10e4e28cc5708837029a2b547508e810e7a038c827825a821f1ea456b8ad3021e3d942bf8ad915c617fc712420f8e3e2b6a087cad315ae1ea4770407f80ae0d7c17e82ff03f607f406092b90d9650ac570872315ba33a433b810f1a31015e566802f075a2b3c16080571c520f0c57183ad159e21241e0838f159a0d7c03f89d913a6328c6198fe1041e011c28187951b6e2b8456f872315ba1b1c56a8ef515ca00d441b897715ae28cc3d78ad8841f123c16080251d2e1bd456e86b30e4623b457087a90a9a00d40e48ae50f3e083a03fc48f15a6217442f875b0bfe18443438e9715b206f42a585cf26161aa48fd84b280af0f0c57183ad159e2124714838f00ae01fc56f428d8bfe18447308ad880ff2b6c393908d15c21ecc2a687770391015e56d8025128a1adc4ec8f4311d900be1af80250b9a033c936914315aa33241808acf071e09b47148ae310920b043a1848d15ae16742d0855f1036035c2ff850909f607ec42f940315b6393c4ec402b80fe00ac1a88a38805701fc0158a2d06ae28c2015c31105920e9402b82e514ca0a345208025005600bc2e680cf24da32e40ba8a49071e09b47148743091a29342d0855f0c6216ac52890f113150c461b6807e80af01fc1b68a490b7a28b42dc8a510b6201fc1468a41074a033c518834314720b2402b407f80fe28c2176cf0b0d5d01fe1d2831114b21cac3968a5514c21b1c6458a4916ae1e541ee828d148201fc1d241c39c06070a172c3a5062229641be8f0705ca29441be828d14820e94012831114b21e143bd8a6114ba0bb44538a6906de29342b49113149216c41b0883315550dbe1be878514c21dec52e828d14820bb44538a6905ca2944012802f0c9e34d44f38ca31bae2922176c37d051a29043c78c39074a1e446e4886e85cb0df4146873914810a36518828d14720c4452c8cd50e560bb452a428d862229641d2836f01ae085440d828d14d23ffc172436f86de0f6c5168a4907ba0c4452c83a50b96444c1bec37d14610a365248a3106a60a341eeced314a10a36518831114b220ec146837d074a0c4452c802b0d8e172424888c30df229341ee884d08cd0f761d2831114b2444c9e981d701ad0a36518837d0b7a28b42d883a50622296478384a90f2a0a321edca4906aa35c21d2ca310e5629543968a61074a29147ac8a4887a720ec6a48c8921bd0e6e363888d07350e961888a590d8e0d0c1ab834f06a628e45168a3514820b241cdd42b27ea4ae21bec72b14a90dbe1a98a3086db28d41a78a3086c300ac01785ad1efa19545e18a6886a30d0c5184321980a09141e943118e4a28c2187c6cd0d9625ea176c5b1149216d42dc85bd148a29445168f0709521e54172ca31051b1cb4530405f902e172482b805f0b361ac402980cd206d09fe66d828d120909968648b0484b700ec650849901c230cc41a8c5f10fe0a1c1878a2084ab3314109853684a7296c42a8b6e84631bd45d1422b848a08f409b812d09a6014a102c07100e6102c6ae41ff9162073a0fac55d01c21d820f6c0511331076e41b807a82af0ecc54e407fa0ae06ec03f40af8792167c249848b196a25a203dc8a902a236d43e083a480930ecc40c804917fa21b203cc13100a501b61328714807700ec53840598192120c2b1405784a605d202ac2d1212900fe16483c3229100f641c82c91b3d00ee02a8057007a016401d803f00da1c9454c406d83ea01ec53a80af150201e401e8059007e015c01d8055040a286c0ab806d04fe3744552875b108a0e8c12d406d80f629d40578a8100f201b415b81e903b62a941d18c79282d076e03d806d03b6055c40e8ec30de601e427888af15223b4c5444157807a016401f8057007601540ab40af807a016401f8057007601540ab872d154201ec53a802500da206440e81ed03b63b0c0ff86f3090a099c16c80c914fa138c5198aa9094e33fc05741ed80f607b203ec4830b2d01ee446806c80f301b41a7834314ea0b2453c406d807a))) (q (ReplayFast.packedGroup 6 0x420418bc23d25310bde02d885a85cb04ec0388a2b070e484457583d6822f04ec17b8ced25aa00d416c8a2b07fa045c11e820504da011c20682e5102a1d4c18b81e70e1a20f218bc11702760bdc96a823d19da00d416c8a2b07fa081402382e5102a1d4c3cf840d0c520e3c527819307b217fc2b48537018600d401289bf1fda3032172c13b05ee33b43148a4f05b24b5451583fd006a22ec08b823d040a09a4023840d032615a42fe81ad1daa208429b86cf0e92030c3fa8c0d05ca43ea17bc11705b215a40cb8195255e122c28a42df8b9a168208bc56905b201cc08b8197255e1454270804f02760e3441581df1c4615a409d911d0b2e16c42cf8195032e0b7c20f80cf05ee0c9ca6642df8ad204ec88e85970b3e173453f41ad827601cc2b48499062e0b6416f8a2b071a205484092d50a2a065424584e1105613f40d6448b82760e1c51584d524de2bac0294317862e01bc5fb9285047a420218bc48b0d96006424c813b00e24844165831725aa129e00c80710ad2420412485150b3e3b4426890a302d242a41eb42df99f60b7c4154317a54a1bec1388316893304ec0cb92d50ad2129c24c813b032e4b540c985692372122c03782d929d214da253c13b032e33b496a85690b2a126603992132a0a1b2c08b4467998a04f42fd445f8eca1d8c184445783f6144a228c3a506d90df61be8308806f281c5b0803715dd00ee01d8fba805700ac01d8b26888b00ac01d89a8879f00ac01d83ce84fb00ec015827c866b00ac01d8334874300ec01583a0806f00ac01d8036888300ac01d86f0843b00ac01d821c887f00ac4fd4437807600ac4d6442b805600ec4014259807600ac12c400b805600ec00543d1805600ec1e84423805615921fbc02b007617821f4c02b1df50f7601d802b1e610f6e015803b1d75039e015803b01cd0efe01588cc800f00ac00343ab8056232a1d2c02b11910df601588c086df00ac01d8bd886db00ac01d88ea86c300ec01588e686a300ac01d88d0868f00ac01d88e0862300ec467430d8076231a184c03b11b50c061378fde85e71edc73a42e5a6b6201c47986a10e390a3e3cf8880851b2cd42588b3084bb00ec0158a0715de2b545988b61068e2c1a12dc5cf1e89094e1968a630651083e82b8c1920b107fe41c87b51cbe0604604410f8eb214ac6b640c59fd2488a04ac2530d7500be2158052800b00140878095005e031404c412f915600d41af83ad0596311c1ff812f1c2606c40a0801501820bfa0a5c289183d0316017835f018a069a097c3ad18e900be067835f0b9a05340978e29091a167406b903f0b4218c401780f790821cac5d0409581ee02542e68743077e04ba04ac005012a026207bc095000a3a840a58099000a0d7c2e680cf24da05340978cc9071e38a4246859d0b42206c03b85ff285603dc7408ed31a7d052e002814b077e069c2e6812e829702547508005034e0d7c01285cd019e49b40a6812f03fe332495c838f1d4612342ce85a11036035c2ff850909f6487c0a541ff86be00942e680cf24da0534097830119924ae41c789891d4612342ce85a11036035c2ff8c03029740fc6a180f793ca312c92d8566812b00142e7809504b6152c0a588b503fe333c0d3814d01ed07fe0a588b5012a096c0028631034d052e04a825b0a96001471d8631034e0d7c107809504b6152c12e81ff029638ec27d85090b9e06f489186af00a2072425984ff1b4a1a0408c828d0f6611b4735801920950a3617982fb19de19fc24f87050e1e079c060425d86be052c04a825b0a9606f42e786af1c7614241d6844b07fa003c29987f2812b22cc04a425b8b9e38a4097820f037a00141af81a70aa23ef40ff86472706032c12e420f84b64c1c107425d85960c1408c900f224a0e2a12dc35f0cd619bc007814b041f4b7400281a7a1623d642c8414b8b9e06f42a88b7d1f7904be0a69142823f210c4e7410f821e2b3204ac3c306be06f404a4005800a0d0c087c72b0e4a1cb45868b0f07362c4a07bc1bd019e450c25a83bf032a14ec87680f70145031645681bd023e4c1204acce3041d01fe701881f0b9a04ba002c025159a00141658acf00fe2b6408785cd15a62b547a180c515c6025457283ed109e19542d988010e02223456e40c585962b3c15b8025109218440a5888d0eb6031456e908d1ea22b5c35e801115bd043e002807f15b22b340a68ad3021e2b9401a8ad70f52025457180c50297380c40e888d1bca4232062c60105962b3c42a85bf056e00943ad8ded1ea227644c1857d0dbe2b6c4468add0e461af4570877315bd025601a835f0786229c2f3886d25ce06dc04a80c4821f05345698e03103a043c4f28c4b111a2b748468723090a1bd4570875b012a3afc571410f8596069c567407f9c060b2c40f8acd06be06f42e7814d15a601fc1c78e2907820f0c1798ae302323c240878ae502962b5c310947082970b2c5678f6713a630cc2ea8a72821f20647e3853a80ff173c0a68acd029606f4165835f021e07fc03f88b3041f21b4228826b1b7107fe2e781bd116a3ef454f8b7d089636cc21181970d010536701881f025f033c097407f95ae06f41af80f9084a2b4c03f8ae512ee22b44118db880ff0b2c56782dd0baa2b8c2ac860700fe29ca087ce0305964d8c0a68ae1175e043c027862109a24972087c485021d) (q (ReplayFast.packedGroup 6 0x20ec5588491121a336410a89af01ae2632192c3251b2d14b63ab87530fae14b45f5409395aa2b2c41780928cb31ecc3fb4643832a348a063c0d70b2e166c24680c700a512d606b84b48c6b42ac6d944f58d9213d215ec83727a5049e4268cf311a60e8c6278c9b05de204440282bd0bba176c6b181490a32049a30ecb1511e22b1a30cc2c91b15185636792928ac717342b146059072399c666422d8f2a1daa02bc855102623bc4768955131e27641b585db10c208b402b45e7a5124e1a208c4130822003c3e087750c0a2ffc29585e70ea918163ba88150ea6179e1b9886c8bc34be4444431386262b5a2ecc6c704121ecc21845d7837a0d6c1d683f9089622d45e9443996ea419444b443581ee21021b6c68510810d164f588d710821a2c21742a791520ab43f38c08849b22a42038409049a003c21e87c121e909361ff8b25080a2c3c16084070812003c2a487c1006a2da442a8db307b222a435686af06da093482b86350b961dac3ca8e1f15822d6c6d58345054d0db62038409001e10d40238c54849b2b7401a84070812003c2a488a91b661ab43e0836d0d5e10e42028b0f07fe175c284824c88732064505424d86862c945c68647049a05ac57b82ff08721fea2ebc4070812003c2a488a9141d09362d882dd0b9e09322eacc51019a12a22dcc4910b92154450c45b3898618142ed45ad86b2153c2a484011845108e2e1892c87cf15447de836da2f6371a093cedb13a62594421887f07ce0a1c1d1857906da244421185dd0b062fb415f81268ad715ac3aa45ab87c60cd22d4c6d30da203046df459d8ea6406c3fc459192ca1a8a2c1c08d0292049a094c12912220dba2bdc9e51326279c4c186090afe05242ee457995360a1c1b7456b89b6003a24ac0350d9e1f1438987110942127c6b68291092915960eb821a8a77103c74c4515976e069a166c2cd1a790efe3c39404858f057c0c642b799f23d4c4ec85d911d900b61df802c84a3057407b8251115e2eca128c25101ed07c608287270f91057607b815d02d22b9c628881b0b1a1bd20aec0f70c6605740f8807710e616f462880cd155907c657380f682bb03dc0ae8ae71036163437c415d81ee0b1c319802515ce207c03b80d714be21cc07d85bd03b23144066815d155e2b241c58bdb156503de28a85b9179e16c45cf8a530aca2e7c07b856b090616c45338e930a2a16e42c140f79d2603dc52385150b72294c5cf85b10a7615e42bd8a29056e07c42c1c795151d07c64a980470eb617fc1a78025019a18ac0b08b650abe160c590839910c2276449f88ed05ce07c435981e917962dca2c1c2d9151e12442ce881b0df228341c542b7973e14ec2bc804701ee291c74985150b72294c2d882b705724cdc5858e9509221e543928d4f02c2299c5ba80d7042a106c96683868af718f4639457994a62e7c2d885659d2a158e2488c8b061f206c18745478c763724314823b12c514ee5298b9f0a76151c06145558d9a36422a3ca53173e033474985150b72151c3958d9116e5151e36686d3211914ee74985150b722e7c2d8853b0b41053640d859a81ef14542dc8ad9173e294c2d885150b7203dc4f98397151d03de5cf8a53019e16c40028bb7029a168424880f6829b294c5cf80cf0b62053428a85b90a8e167440d80d70e562dcc0fd86b90605151e28a85b9173e14ee2488a8e8a2b294c5cf85b10a2a3e22291c4a10a8e12ea28ac07709220c3c82145138f7609fc87243218dae0c8225cd2130dea12f425c8ce90f3112e637a84bd09721df430a41e38d9a1b1c0f1433590620cd227fca0d1fe913f63918cea89c70b2c79444d380ea01c430943cb82d60f2c17f4451906e1f449e9420b84161142129c2d304a511b624884b9097a148c236846b2085134658880d683c71b2c97581e2898300447934175859205d225ac06b0b3512c636784b0872f033c1cb903f01ad12c63e387588957219491e8be6895316842ce8dc9276a035a253cc7310e237241578aa282230134088826717dd126641d871289171d7c8a54471882a2eb2230c81b08c2035a220d33315fd107e066816e835b1b5c3ab4117958216f45ad410593f22afa004c569006a01c409d8a4f035a045c00c810509160024165921107b2065c2068ced25aa17f43148627076a11c48b194a51b062084067826119ce0ccc20f89be8013122c08b8019027615a422088570c521454676880d09a2444400484a721461e3443944418882122e08b856917f6137436a8515210208f48f182711da1110608b8019027601c422082d1081a4842220c03522c6041452781ad022e006409d80710ad22e9c220921107b244fc20fc41f108203dc2d48f22888300d452781ad020a2e9c8b18025022e04ec0398569056e122c325913b13b60a3467685fd0bfe36a417b89d9127e48a442085b11e46291c2ce83e301561102245d13f174e458c20f8caf22c6009447d88630f3e206440e849f0e21107e4f28c4b10820bdc2d885ff00f9041608b8019027601c41fe841f0916484424c82d1020a06c458f85b10e0e2102082c3fd083e04ec24c8ced0c4e4a6496a825f091601cc2b485fd1b520ebc08b80190332111c199810518562c7a082c109020a167224cc1170032122c88883fd027601c49088819103a06b48098fc92119122e1fe8117027615a426e851520aa) (ReplayFast.packedGroup 6 0x136c2fe866b16f633f456383790a6e4bac360437981861872179c017167e00d40d7800f0e061b02056c035035e1b5426e80ad026a04ec1798035035e02b418b94c6815b2d8400c8035035e005c59f80ad00122d449278f58815b30f436a8035035e02b49938a3723aa0de430940ad9ba6475494a80ad047a09c414d8388862f04ec09a856f09ba1b540379441243e014c265800e802f00d40d780170aaa0c5c08e4555998a4d442fd828109aa137416c932e823b2d4401a81af0aaa04741fc83fd162a03d45b08f590672001457e411d806a06bc5f18afd14d62b1c975811d16c1155601a81af0daa137461e8379032a0a0433a8012802f00d40d78669062e005c3224317a102155431383168c8b2d4401a81af0c8a19cc5b046758486487c28492988ce70b2c1688afd023b047458a46458cd233145b08b51006a06bc29b837905022f8c3398f5886f330f436a80350c8a19ac7ba80111a81005e01a81af02d6187436a8c3d002e2f8c14083110cd60de230ed38b035e210433980c1158e18741aa8b3f07f22f8a339cafd1d4a018a334ccc5006a06bc2fd84d509ba0b6433390a91fc62cfc9138afc8c8b41445cd9145256e159a31ccac7167e0d546b88b6080bf151402f45e98582253468e45a98c9e20b47d6459f806a095a185c30b1239162e40e85a883b307645214495903a1252293c5330a4e1aa201bc0371661161e07a85368aab15a4140935109b6189c84085fd215208f4188838b103a28721ebc16d07ad154e9d6819521a9144e0ef82c71bdd058e36b8162898f37b442e8af307462cd225cc2d11b15125636a874502620e2a1f7c82d07de15e2243c01d003e0bba1bec4c709860df203ecdc900f902be2cf80af09261bcc98944738dae40221b6c35b059232d43ef8dbc868b0f7c012834506da185a228c6cd0d8e2054975835b1ee1104644d8bf118350ef63da88a30eea3494208889b21460ef440a8bf11ce9106e1ff8bf287f7229c7e2883718fe121a1e3c8a7078d0fce2e6807c87570f0c54e439782be0052150c2a126ed060641c81811139031e2e5835b072d01f606b807d018d0e6e2a888a90a250cd606b807d09690b1e163838c83970e8c19a82b903950dfe1ae82d115850d8e9868828869f471463e433b8fca1f9c45a878b18e630e431c81bb089a1ab4188c29b05d3065c299800e84570ae41f94079848608f4115800f099e3f4c03c428187f6334212bcb5515ae095c14042d78806308a169cd1f10810ace06a9102838320dc4568c411f8e282c3e7800e830f0d641648401088e07040c38071194e0c9c41d856485430c4448d42818e562d9a12bcad7182e2aec12b8353069e2ccc578872d0e4a2db41cd8b6884ef17341cb42579eb22d14392800d16d105fe9fa943882e736cc45f4149858e0e12050c8a5107218dc15080a1113a1f446d9412987220aec4b0895f127e2544174836b233e0a040bf808d029204a20a7c39105760d2c4f389e513d624fc4a888d71a1e0ba41b5919f085e095c2168227029e09dc0b9808d18d90a761d5891a848f2d9c01a8b8682c70b5c9ac415da38a2102096cc89222d003609686c7001a410c2e685b12a3504b63638491025a0b241698ec2825b20ec363800d1041024e64493d28103124466c81fb001a24343638c8b20f650a42cf943f08e601aa006c491121a33643638c8b102e34542b489af141a4f4c3cf800d010204b40ae84a90b42415c83d85090c8a1f14049415d9a2a02045e8412d8102003440b8491121a336468a89af27a61e7c20d8a0d0ad2035c40f86c719161d6c3c287b310f21e547ff94790f06009404985a10b6217242e68a7702f60574096838b071a0e3c85483d9137e275433e415d95d227745594093804a207c3ad85ff20ae011c0b08a7702f60e2c5968b2b1ac22c02040c00d102e12444868cd91a2a26bc9e9881f0d8e322c33480810fca024c2d084bd20ae00e41ae818e81270ccc2e484348103207c3348333001a020401c8c2b0922243436384a90b42415c25c4081903e19a400688170922243466c8d15135e4f4c3cf841b141a1b1c64585cd06ba12a42d085ff20ae41ec02387c5081600948d18a771d4649546b1400d902e12444868cd91a2a26bc9e9841b103e1b1c64585870126003404080cd249a36dc23894608103207c3638c8b102e12444868cd91a2a26bc9e9858701260034334858b0836283406b803914fe3cf425e81690716249c04085e906cd0206a1487c5066600948638c2f0b7a0204564409389221e543f280cd143100362c384911a2a1b1c645800d0baa1e3c01c8e830e720574a65400d9a2a0acc248890d102e336468a89af27a63c642c380ab083615a406b881f0d8e322c3ad8ea7004a024c1bf905108a21df46db829d12ba03340b1824706c636bc8d28447001a0cea228c587102e12444868cd91a2a26bc9e9841b0ad2035c3638c8b0faa50a460887d914fe24dc0858a5686ff124466c890d135e1b1c645849508a250a46088a7f19d212f408582b31b66295a159cea70869024e2c3858b0922243466c8d15135e4f4c20d80d70d8e322c41f837f0536062404984bd0d5200e406685551b6e1f54204818f81ee532a049c189031e0acc05580251d4e28343ad8ce90fca154c4ae86ab07160c2c6d7832f0bd246948c3872d15ca024c56746698d8e))))) (q (q (q (ReplayFast.packedGroup 6 0xccc198803501e2041c3c9802302822fac34f80d30136435430986990d361bdc0a681a6820f0b44207883900220cac4f186c701a61bda078c40f05a220e401a807300ea008c10d87cf0d8e51cc86a40b385a2103c1c6815f00221e5405940d385ea13fa059c83900f60b44207833101a602cc14c80ef89a64352069c83905a2103c19886cd03ae1bda059c83904361eec05290d50a5e44448434011881e0b4401a8011058e0e12008c011081e0b4441c8035012a0a5486a80b302a2134a059c83905a200d42078011012a0a54037829101a60e1c6e28a8b21aa22fc34c869b066603bc05992ea81df0ccc038903b06ce12d40d340d3806a0b442078011012a0a5486a84d3002200d40c68161248e0b44207809505222a2c199829500de435441c807b0d3602ce16a81a6812b4844124804d0319004620782d1006a025411f8010812b449c011401185a200d4207851315160ccc41c809500f600441ad80b305a6154a059c2d1006a103c2898a8b00220d6c0784011812a36cc9d590d504720b4401a840f0a262a2c05980ed020e0424008800e816702546d993ab05a200d4207851306ce2a2a04ac2d1006a103c2898a8b066610d2011c385072e0e32008c52707ae03bc00a8c82801300243c1803522c50026008800904ae211c82887c5171a1ed427e40118012095c42380110acd004e3a980790ea100460048257108e008c59f9051012a02cc86a8b15067e004c364875300221d4403c823d16c2034c4e4846309f201cc16c8363021e22841c388171fb205a429b80f507e60472087c00900261b243a880d31392148412b8847004641443a9810f0012004400986c90ea2025401180b304ae211c5b080d308c60b6459f905121aa2c5419f8c9f01ae04767ac849a821f20dc4458b8d21ba13f2069c0130d921bd2059c009012a004c36487530ea214ac4e480b3059628ea059c00920a2025400986c90ea6090c6d987510a56184c20989c904ae211c011801100f20e1c0598afd076e50fa059c257108e2d8404a913d06ed008e011800904ae211c828809507fe106c32d84fd1719008e0048257108e025482880130d921d4c008875100f2311c57e824300462c5419c8db30869008e86a806f0b26270c63040138012095c4238013004502b67c7817317e501be41c8d6e8047002412b88470acd005e1a889ba8023002412b8847012a3a645e38019048a1b5c08784730022004e3b9914d19d50046004905104ae211c5c28011111632f46be40118012095c42390510ab635f2004c035035e002409d801105b204f412286d700261d646498473182a136c14092cd0841004e01a81af001204ec3db801310863a8a009c009006a06bc008813d05b204ec09a8255002e01bc53785f30025005e004803505e606ba009c6d7264a3ddc029800f1bee39e2008c035035e00242e98317002239fc4218035035e002418b813504aa4a1470f94c680232e144218246801300d40048013108615bc26e81550bf5002601a81af05b2002400883870716354411e8cc50cce47548408023173e005c08e4023998a065c0c985fd257a14da00bc035035e0b640088d51198a199c42181548023002401a81af0022210c0118017076a3f8c1db84d50642119c02391d50a0222ec3f98ea2802f00d40d780090022210c00b80b308e5005e01a81af0012004442180231c82005c16c80ad07d64d440698703001e065c0ca82e481a74d441f58cc5006a210c57f8b41071e0b642e9880b0ffe047c069805302d214dc06c8195001e090c1c683d91a26251c49e82e703d239fc260824681a700d4421823d04e21d4c3648e80815b004442181ac804700d40114017806a00444218017004648da00bc0350022210c0d785d3075a2d041a983128023002401a81af05b2005c59f801106aa0d2c19f8ac715fa2c5405680d3198a1dba008c035002e00240d78011076a3f8c1db84d50642119c1bc8840802f002401a81af075e42a426a8bc708ce0de400b4011801200d40d782d900221c0c0568cc501a614dc0b487e328620dcc206856a81a700d40d78009015a1c0c9758033158e003c5b093510b7a0472056cbc724de136c9664011967e2bf41c78009006a06bc16c82cf162a02b406984730022159a069c035035e0b643ff8cc50a6e03646898947129224f44b08d05085a089c57140ad82d21f8ca1883730ea61b3c8df4009806a06bc16c80ad09aa136c3a4874d0e820e341c5916705023f8c0078009081a034a0d6c03502a9034e5d38035233a210c069811e815b00d40d780ad0bfa17e46628245035a011c6a840ad806a06bc16c80ad0a6630fc662846723aa4204188838701ee169c29b861d1086008c7218b41108203041aa8ac8815b08f4515838b053609c43ab881b05d217f2009c035035e13742b78c3d0bf602b41bc8013264d0de68ea908116f616fc5a840138a661b5411e91e304e20e24768829b0025095601a81af026a17b412a813d0daa0c5c1bc8e7527a90de601a81af04aa04f418b82f382761edca6342558bda00d40d7813b048a2f1c0d687b70022531a08ec0ad006a06bc08e813d0bda2f1a08ec035035e02b416c82f3009e05b4312816b0c564d249888d5116f6095408e800f16062cfc9758cfd158d0bce01a81af05e6091436b885885e700d40d780ad05b2331400b8b3f05e6) (q (ReplayFast.packedGroup 6 0x1b4432b43a190761b4c10a8ab0872f06e417486a88407172c154820285170d64145429187f20a421c0c04d1921012e295804a840b18cc102431b906e0f82009c473002502be52f80ae835f21440d741ad863606b20adc6cb02b5028620780a08213229c084437f8ba61a021bdc5d30c81050e2e98142802b174c00a41418ba605021bcc5d30c7d0dde2e9857286e7174c26f436f8ba619e212bc5fb04ad0d9e2fa825686c717dc12b413d827a095a109c21304ad0d462f282568673189c12b43378c56095a192c62f04ad0c8e2f68256826b04d412b413b8276095a190c5eb04ad0c5e3148256862718b412b43118cde095a179c66b04ad0ba6312825685cb188c12b42d58c42095a169c61f04ad0b3e26d8256858f137412b42bd89aa095a15bccc504ad0aa62b482568057215c0048cf2803b007401542a5890e0f72145c2c9051508ae19c822a85431dcc2ec429b909a15e214ac3370bdd0676038819c8527212c1e7429186ba2f4a13ac8471b29012e2e7804a84e714948f8425b8c0616a212ac84d07dd091e2ac857a847f228c2f34219880a1812102c8650e61080e457869283ff20c421b40458b920112057c3c9015d06fe274847c835f15642d941ad86460c920cac00d08d9064e6728204831b096c25941858a0220220bcc84d153505ce41789ec82d71b3c508401f803e0e820afc8b31c990086010843e82b7380c228415588020dfa050cfd1014105464558ccc829320c46bf413385a2102a08fc359194d04763de8bc8821f1b1c3b6410987861612083c8a71a0503d641d901681df1ef466340d391560612059c051267d029e3dd82bc81231dfc0bc40798d9a04ca02fc8a30431015e2fe8256806b213c43f402380f2423402b805f1f221ed42b686cf106e00d46638711093e355c82082d909ee008a02fc0570ada1ed43678753106e00d402f899900a24104388405f8d9e3ffa02bc0350ef2015c0488837197a1e8c4cc888680af1ddc70f805700be109407b80a7103a1b5c36a8745092a04c41c68fe329d5029e02b80f700be01e405980a719aa2c3438f8b0e814f02cc02b80f7004a1d6c053805f084a01e43da803504ae1cbc183883905a24354207853b0702192c069810701de2764651884106660cac06c8ead01e9041e053807929bd03d65ac871f195903be004885b098e040c39f40d3881e0b4441c8da5187502ce02b80f70eee1d6c053805f084a1ed401a8257106e1e9c3888cbd092e2f1c0598d57210e22840c8864b01a6320c7f194ca81a703dc012842501a603bc70482a481df00244c58c4b10b61b02069c0f70e7e035c30a94b481671ed441b8cc6814f1ed41de88a30eea364c69280b3078a029c61c40b39146364c0598775077a1ed401a816d079a09a413185e720e21b5466f908281671dd445183bd0f6a3eac4368fcd196a029e20884fb208d017e02f80911156015c3da88370406319c6bd861280bf01e4448405780f222a402f8057012b2414846405f9152147a02bc0b3014e1ed4454809500f2015c03d81db0826355c40a946b16722d6c58782a900be09ca02bc0b3014e22a404a87b5232e03c459c80b30f6a22a40538095232e03c458780571b66003c0c48cd51996045a02bc0b30f6a22a40538095232e03c45928b0f058201e45bf8b5b171a285c0048025006a095c13a80570c961974330889906de20548b3875b29f60adc09283e880af02cc3da88a9014e02548cb80f1161e0cfc5928b8d072600d412b8b5b0abe0b0450b800907b2009434180ef0d66312440988e500ae17a4142895f12aa274c306860b01a503be149803504ae02cc3da8b5b0abe2e3400491670eb21d6c25f88411b2a045c2ff80ee81e300d4367855b032e36cc034829312f251a42348d6c81671ed403c80951152029c0598d570a3e154438f87f30ff62e145918b0d166e1d6c14f833f147903be2a888a90b9e1ac435381b91b66387c41240d3872610bc6a582a08167029c3da88a9012a19c46938549270a226440c80b30d4e1ab403985cf01ea06fc980903702b614dc26c849d0a6902ce3da80a7012a22a4338938511322054a3588191fa21524693807320ae02cc0b5816702c205b46a880d30a6a332c24e858681a7152433888a9014e02549c28fd10f6a226440a946b20ae02cc0b0881902da0e2c03a87470b3902ce3da80350c8e13ec73a40a7838202468468079a83202cc04880f700f2103c48f4079869202cc04880a70f6a1dcc23986c90ea201e407b8035139213e429590ef1402539a048c0a70f6a1dcc23986c90ea201e401a83ff188e196c952809081671b243da87730ea200d405387730d921bdc46e8348814f1dcc5eb4095915207fa008c01117660b4401a840f014e034c04a851315160ccc41c80b281a720e403d87c301dd029e20782d110720cac19980a7016701ec21a40a780222eca04ad211012a0522011c8e9289e1fda008c40f05a220e40088331004637bc22e8c830522386c0ec821b0d8e405437d8465014d026e19981a680470b44207883900220cc401181df05220dec908402390720b442078011065602cc04d82710f32141c01189e301a63362011c01101660b442078839071a057c1958333066200d43c980230282086c053807505321a7c86a8443117e1a645d481a6813702cc168840f071a057c41c80110656) (ReplayFast.packedGroup 6 0x75c285924d00964b3200dc5c9032a2eca00ac07f02ca005431985c90b2e120c00d8ae700b201b406680c3008a01f46c5811517ce1b5c11d87d30a5a079a03ec6330b92165c241801b02ca0164573807f002a01b40618ba3107603d410a924d1abe518424c406d80fe3aa40f88840802b18cc2e485970906123400d8ae700b2428c03e80f1019a030c0e383ef00da00542a282f306ce1aa4195810b097501f62cb8483091a01f479e81c680db21cc036813282cb18cc0b285cb032622bc2a886b1037231cc435419382ca064c5d940f1969a03c425590a483272b9c00684910ae2314440d823082cb18cc2e48193115e03ee2a889fd0d62059407d41c7a1460b641f78bf910e501f679e81c702d20eec53f807c838f04546a8804d00f9064e2e48193032b00e40ca419383e2533203fc07f196a18ec16f83f482eb0f7c91c827282872a4c13940af95722acc71c8ac880ff05d40a180cf015e01fc2728383297501fe0a1807f0326033c0578303201e1a440ba842d0c66219445e834d0b31050e21683c90326050c16484d11b1642320a1c193085a1a4443285470c6618f40e383c91b920c5c1288415083620747018143046e03cc185907104c20d94182443786e61d62216c19310e61dd47558bb288435194258419382ea0fd406781930869102e40f8d64865f095c77e8362832718cc2e4832f066a166c2d0909f091a338c3cb8872802b08e43c0819300290fd61fa8a5308150fd6197836f99c62eca197ca5f15cd094612894cc846f18cc18b836f1b9218f434888bd046e071c1e483f501e60cbc0a18198846f1b543db8e7520e2136411b800e88370c0c0fb9220882b0b2c91044138c9a193c5b14411973a02ba205c1751081101e72a89d706050fd63ba85470d22219c1658d55110648820bac5e102ea18ec16fc0cf05bd0fce5e28b4085bf123416f4175976e32d40ba85e084a7085412943ef8f2e014c6e4859b02d221ca00cc0191cee2f1c027837287d7181c5ea43e9a6aa1e521f0c13507c239dc09e403580020fb44f2803487c30b1c36a875087bb000480e43d7903a1b5409e838a85030b3c14043cf8cbe181c6ff43cd857a0d9a1dfc13504ad09de006833306ae09dc56043bd85a60aa45d442e380720b8c2e4819485c721d417142f985020e1a090c60902420be42be417f8aa205fa1dbc5510ff209a415843b586b64e0a1cec82f0cbe358a1c6c2d505d2014a1c2c8b5062206d476342ab8a920bcc356425f84be0aac6ae4379a56a003a1a0c5510ff90cae2348538843750ac9fa90d8843320e4455881d0d961b3410c839d04360caa19ec5db0ca61a3a195c03306610ca616583b9201a07641df816106f50c6e16c800f28f251b418d43278d96389a106c20d068108fe192823e863704f41c641c980721b2c1fa8171039212dc29884a48633153448c42f98b2225fa131c3f9070a015494784491bde51da11fc31300a507b60a08015018107666c1934903b1062e436886b062630e208ec8b1181503d636986d1018503c62e68c6e813f17fc4338bf480271d6c41c812d0026027c2028471082a105c20787cf01e2445c5d940f1914608fc50482b0813f004c04f8bb3015b228c482409f802604b43ad82c91bd6263452f859f06ee3a5c2478465196a027c5da82fe81032af40f08ab88027004c41c812d059202040568327113a226c3e78dd30b4e135c1958a5329a502b68c1883908e2105c3e791170eb604743ae4081802620e4096808108e202b407880ef0eb903c620b888f082a20e488b40ad880a1b1c051805b0c71028e1ad832c8103004c04086c701e1020609680130eb620e42cf8081042e085405187bb115222840568dd101e3016c2b340ad85921c44a398da5001e0cac0c8818b06660be417a882101ae0de48ce816f00b650ac3af40a38102085410b875d131a02b46d988bf190e028c86b85a6815b020410a875d131a035c41c82c911421f3c5f5948909ae1194019832b06660572040c839059202b4410920511421eec040875c815b0b2441c832906b602b45718ac708462d42056c2c910720ca4199805b014e069a009c12d0d9e1f1407a875b0ada1f143678023015a07b4037840f0026317407841ed8d9e1f143a9856d004620e4164859f063603c4410846f04c611c419e837303da4812131c6cf0f8a1d4c2b68839059214ac87784cf28ca41149898103009a37d2078c8bf21c2270c64340ad8eb61b3c3e287530ada008c41c82c9038203c488a8db3015a003c86a852928ca41144c4871b04c60c6417e43af801a4712096c15104fe2bcc4928afb025a0e6a193c8370c6a2272078c7c5106e229477c80f11f1d09fe0968683031d07860129010830316e42b887950ac505467ae8af6811b060472f8db280431b143618c35132634c469c81af0d460234010412d82a204b452394d682a304b44928afb01ee21040f0892502a22bea096cacb025a0c9c456872515ee154413f8db321ed0c9e0e08bbc825b101c2049025025a2ef4a8a88370f9e445a096c4071b66409420488ad00461f042a487fb0fe610f415786ad159633743928af7106e04b20f0cea906663a9c45584d3080a20e41d785a7064e0cac0f0890504350ebe41c840511561f0444d40938ab239c47b3406980d2024a196c6c70b1506b616483a110760cb419481ad0d8e))) (q (ReplayFast.packedGroup 6 0x38ac57d410b88022b0a07dc01507f23cca078cea70177017c21a409f8e72005204cd2df00c5023e15d865f004a30d449e895113263ac42b081d71de606bc36283f7061a10ac262873b07b60dc203fc5591c41017e00a80178e722eca00ac01500fe005c07d8d8115f205b43c288a300be3f446d88340803b156461a857f0afa15744c98851011e11dc00e408f90a2156461a89930aba15fc1d2837d1226177a03fc1cd002b00545cf805f2995019e24b818c80bf017c00b8015173e338c6f5828280bf019c48f82c9002e20e402f884106663f842f08f7106da1e3c4a54067923e017c08a884080bf005c02f80231765017e1b7805f1766005c4518cbb002a0b242cf884106660f2c0c2837a80bf0dbc00a8067002e01fc451808306de005c047805f0e3e2ce2047c01710821c7c19f805f161d020e65d83b90596065463991cd02c2076203fc36f002a01fc59b8b7303e22d2203fc36f002a1c9c5bc8b3d039e2d3a00bc10b002a2e7ca65801707e6026200bc14302b201fc3ba810b002a005c0e3884108a62cdc36481eb0dea178480685050769005e0858015173e02641a9808f00fe1cbc0ac87db021600545698ad90ab22134012864f0c02005c1ef8a4b1396027c4f284e91326176c22a850f099225cc29f40178c02193c2ac884d002e279c4f289e91306264c4d380830afe15f42ed86a3033e1a3422a89750b05005e300864f0ab221340128179188a0a1c43d82370852005c28c833c8133042c00a8098811f056403f80f1011e05d40f5810b031d023e03f80f1011e07ac085802502f6042c00a8b0116322c6c2888b20811f056403f8775037e01fc0ac87750062428c6a882b70176023c635824307ae459a047d0a3071208f4047887281771dd401890a30176015c11e82c705e105d63ba803102ea06fe18982bd009629bc15b41758e060b448518d51070e0e2c15b840d047a003c02982cf064a0efa05dc20306c6023e19280528107183c277407f821600545cf8be1011e14940a1807f02b2020c3ed801503ba05d442080bb022a1e7205dc0250db60d4c56f86010c9e02ea0bac10b03a9023e5f0807f02b2020c36d87db037e05d40e2808f095908de300864f109a0094622825502f2244411b89a30d1e10a442042378ab230d4128408f8c02193c2ac884d011e193c0128907167209b442041c582ea042c5ba810b0e4a2b620dfc0150fd605d603f815901061e14085801508f21b1c19494ca8287042c00a8bb8813f156462286011a0d01fe0858015173e01fc59d88d9108101fe48f807f0d7a06fc041810b013e10e459c409f8d66056441d81c508f101fe04f81bf123e45945b18159010620ec23c86c700fe450204fd4cb0106247c11b879d123e020c0df823704c2212c0128159021600540a189e710820d4c7a18333130608ec012878511da027c43985e103c641b20a1c175028509860ac80830f0a403418983b5048f178442041bf837e005404187eb046f056441d84790d8e0716a65807f83f601fa0dfc0150db1020e740889101e22134130802502b21f6c085801501062dcc5a48b810c0216fc44b80bb8ab209b4047c9e713ca27a44c18993134e15f42ed868d08aa13140df4083a4ce00540ac826101e221340e288950ab200943ed86b7046e18042df8897069609b44f389e513d2091c4c188ed1326269c2bf80830bb61a3404784c50a7e02ec47e897c84db18042ac884d10f621fc0bc86170f5610a414d868f122226944d1898304a3264c2bf85830d4508de085823681e34234448825101e209cc136883b19fa225c55f83331d52028c164882107420ada139c0f104a209cc41d889706663aa416483a1056e208405185e084e71cac2888acc84db1444586426184a219547c44251821608dc5b9423b99763eac11f42378e562b62101c313079907c628885f083cf32fc50341cf8a222c4a0e3cb2f0b7e2cd20accbb30216005407b884102b214520cac3b910d9042e07d810b038e065484641c781f6042c45781ce832b1dd445781c70405042e085916501f60654740810b821603ec0e681950f39042e07d88af039a1e1410181951fa200940f8810b0ab2532c2da81e726722d6c5f48b5c84070b9443541f181f607340ca80150fd5079e139865f16ba2c748f98b5a83af156430493ca839b03ec67180f11d523d647c441c799c61dd44578fd10d92309c43581cd1b86071c6e341cd915e364c0e68baa81171adc370808a838f09b46bb875712da0dca0cac785115e064e36384f11d2d059698083628217338c07dcbb3021603ec0accea9022a17840ad836d0f1e123c11841158d8e3aa42f08ddd06da013c336410b976e03ee00a81a681eb213433185170bb500a60148c3702b103c600a80a1838a2d22041c55908f6309200bc0170f6101fe15b869680fb0f7c1c882bb05ce433449d829f18660a3c3fb406d892217342ea405f906e228c4828c211712387200ac01500fe063a025c2bd04ae00c61f0813b0f6d005603f863302ca005402f8383014200c47cb86371b86014c3cb81690b9212442544015802a012c10185cb115e18cc04185510d6206e40d98c7306fe38bc03a8533076d012e00a88af0c66172407d401b804a2bbc32f8440802b0594319807f0b92016400a881b102e035c5d984910b424ed400d85710baa4f2402990a70a96) (q (ReplayFast.packedGroup 6 0x157c01d877100ba18344d889d3073a26d403083d0808739fc7578025007e15d405d810717661cac4f884350d0615442e480fb13ee2b441d18e47108227644e989df135624fc6518c3312ca235c0bc8121122e24d404b827b023a010c0d48c851f11025e12781f3073e415c40780ab012e1bb2090c00915a200940bc86ff11fe26d408492670f662b542af865f0e522a0c6b88fe7194a0a1c3d883d9159e147474c80e58b5e0224072411d801224d44c8830904f618340d081470b8e157c32f85dc821300940bc829300160f9472240fb817217fc82b8d99055e274c6ef8c330f3e1ca456a40bb9d5e1d6c07d810700b61b3c5d9872b0dba1ecc56889f115aa157c0ff8acd1076210407b80bb0ea5041e00a856681f700fc3ad8bb3086a036e45a80b90aa211fc82b405f8aa2017a05dc551086102e62e48e61241600e464485231bbe0ab400740ad801233da04fc0090752186c05c8bec812b0ea430d80b90a7900c609a8e1f0061020e00485571a9a1bbc7a6403f807e0282036c83b0f661b3c38887a3093e085406482b71b1500fe01f80498b6a3e2201fceaf10ea210200bc13b070a28ac1c64009801200560128015013e012200ac0150092338c00b4015823a005400b401f9762344200ac015009225bc01f8049002a007c041872b00da2b92041c01f009200545c3806d8382423200fc049109a007c1838ea701062b6c56f8acb15a61adc15c8559012a01b455640958b8602dc3754083803e1cac57a8b4901062c8c7e88048810701241f6808300db173c0364083802a01244598abf0aa203f45ac406d802a06f44598e610aa20f9c6e3833b08fd007e0248015003e06f4041806d1599020e0248015003e06f43958b0d00db0d740af8e60803f21340248099003e2b6c56f8acb15a62ab435b85590b8602dc3758fd10c91007e00f872b1701007e4f780491fa2026401c884d0e56284c57a8b49164615642e180b705762d6432f808f13160c7c756849701b6343423a8581024225fc4c3896510a6250c0d786c3003e0baa024c107009101962e28aac8093005403283c30092005c01f83ab0106149405d8877181e360463980f70b82338404a806d15b62b6456f8acf15aa2ab435b864d121101b60248065002e00541d5808301760f0c6c088770b82303c6398ce11d0e02542928eb3058242347e283fb015a0f64204806d0e561acc5ac8285157d025604a8acc8177005400b8065142a005402480650176005c04183ab007e03ec56d8ad915ca2b7c5668ad3159e193c35b8559100103ee04a83430e56059a05dc0050b6d020e00a83ab1162020a04ac72b1619019600a80bb189a2e7c00a80bb116204243c2809502b202ec08480150f0a01941e38d8118720f1428286f51c221bf2032c06502ae02ec0848143002a22c43c280950a4a01246d7803f1d4e03ec23c8e9703d211d45138ae516a62e5459686010ab23d342be86c30d8a25fc4c3896512863bcc78789c106fa104c1fb41578176055c084416798fa2e1a08ec015189a02ea084c0bb00920054084908d106e3f141fd80ad0f761024309852f03c9042674080f700cb0424024c01700920b2400a835900ca0054458823b0bc604741e5850906f5019600a83c31162450c74484a68093005c024801511621e1404a806502b304b41254065802e005462680170092005445887850326055c00a88b10f0a025401f80fb080a0f1c6c082191872141403283771801055e00a88b10f0a2b64392819316e9050e00a88b1184e364c4db8c3881f745948f480f1959e1c9459240959be60052024c015002e22c40a1809507660fe44ad82d101f60124078835d010a378c19892b5089a077c1578248812b005400b88b102ae101404a415782f63ad20a1c015002e3134011815702e904267538c7c807f0054458803e820f0054626801681e300541d98262813706d4201844e807f062c3c68c73047e334a00bc015002e005401f80bb02120f0c80188a70b3e03c41bd804d02ce026c6dc40f1802a00fc05d88a70ca2547c00a8c0f2006041c10240bb807e04b400a8bb30e72050a036c8370b3e003c6e98d0b0a5e0ddc8aa405f8b9212f201fcea3002a2ecc05d805f00da056c875803f06da07ec3c780c109121bd2036c0bb00be001400a405f81e201b40ac8bb300be00940c2817582f60904574415980be05645bc806d169e16fc0cd415980da02ec5d9805f004a05ec0ac80a9002a0d740f183b305a20a4407d81b7141a314489986fb091e0dea0acc06d1d4e056442085bf0b1d056602f8bcc828721d421a41158e5a018a036c0bb1766003403684910b9a0c3c11840bb81762b145d9811515c20d5c02f8b79112e05645a7411580be045405dc0bb1766017c00a814302ea43ac01f835901aa07ec0fe818f056e08fc4c6825706c614ac2d384d308024c6a0c7c0bb002a050c0ba90eb01aa256c5d9803f03fa07ec05583590592017c2db8025109a063c0ca864f033e21ec39689e715a6260c4dc419f8f421cb456f4195957a2d1c2118ad8831f00541e1877b0d923aac82583cb09f60dea0bac05f028616dc0ba4185802a256c16880fb026a04ec6289133047e0c8c19082350472003c09e849d064d05d604c884082872ecc0ac8143176505661e480150786104443940bb9d0e02ea0a1c00d05c62ef208acac516f2) (ReplayFast.packedGroup 6 0x8dc02e843510761b1c2a885cf0542346405f80ed081a278c415401b8306057407c818300ae08bc11b883b000610d402e8551054203240c18003086a1a0c00d801524aa07aa064c9e51896032408881bf2995044630391c08193080c576405780ba10d411b88b5017a03f420180390aa219dc0648057040a20ac4f183a1010a440c4c292d880af10d402e8237017a060c8e28003069e030c02b8afe81fb1b1c05fcc89002d02f645a81bd06ba392c05f8073080603b404d844b02fa0abc0b48155017902fe41d86c71912003c24c80a50a92085425187f325d61e5405f817c81e71c9455640b3965e280c2228b0480d3060400a4057965a2b242bb8b52802f20ec86f400380ba08dc21a8003002e07e2014c81701de02ca00bc017005206cc09d831100e615442e78d19072e1aa416c879505aa0e34515840d00d21964270805729d20ada059c81728f20ada034c26904bd00a664486c70aa2173c68c8029102e50ac0888205071a014c1cb83bf05e61382014c6c701de00a200bc0b300d206d418883fd0276005c0cc82d905a203ca034c8b5191201a40dd80fc80d322d4644806901fb1e543f987f50a9e3072034c8b505d20ec4155837880531b1c034831a800708dc21a805d00522d8c6b88f591592000c5a94029846e0174014800d205500a611b843500ba1f6c07e82190242010403e819f0722053c30b8d4502e60aec0c28129267610bc13e8917005235c4084402980821a0c07c8003035203ec0df8028843310d411b80fd00ba495410c81f980ba0336006815c800721e415482d30b96000c2cd8dd1083203340fc421981f21a0c2a8800d03d61dcc02141eba76600044af89e510820b841ca83df267610bc6a287ad030a0a7c10e879f1fee443a07ec05d03d6010410c80fb116a1b1c2a88227021203f441d80ef0fda003c0da83110d5a0ba41c6879508fd03f609381a101f9089e2a888b5260e398418882e9071a322411641eb80ba08640f58219044d08261048773284e26246e8420d8572083211bc183046b10ec115c7e91eb2425a059c8b5260e06f473082f306220e34059800e844f00049d941eb916a15444f28841238a4c1c730864b05d20e340ab87950f3e1daa0c1c43503020172005c1eb0306002c1b0866302ad0866006805c840b08245068efe840703ec0008b1a83fb00c402b82c7059e0b6417c41f38eb632a20f8c3f91ab500260048884811f002404741ef80120faa010c0090041024e0048092802b00548ce4011802a004201bc015006d07ae004822a8253002409441e580120b0a0a7c009029d077e00482f683bb005412e41d9802a30420c1c0090305054e004815283af005416d41d5802a41da0b9c00902e5073e0048da2839b00543f741cb802a22e20e3c0091e99071600482c4837f00549c541b7802a46fa0d0c01523f1067e00a91f4833700548b8419580123d420c9c0091a51063e0048688831700546c74185801231a20bcc00911dd05d600488ec82cf00244724165801226520afc0091949056600a8a2282af002443d41478012176a0a1c015172504f600a88b6826b005445d4127802a2c52090c015167d047600a8afc821b005445f4109802a2b1a07dc01516a1039600a8b9681b700545c640c3802a2e6a05ec01507a902ee004836a817300543cd409d8012216a04bc00910b90236004886081170054571407d802a2caa036c2a9006201b4140825680db012c01890a925320e1c11e82d900a60b1c19b825680970ce43bb804a80c3005415d82b916562c54046801080bb00ac84640598b92154405c80db20ae09c413587fb191206d4176402b886a00ac5d981c10735010600a8b6080572ebc0158e8080770b4c15481650d5100ae00a8009007600ac75786ff007e01645098b8517062b6c59b805d17be21044ec89df0b6224fc46b806100da2c3407b82a90aa227dc25c804080db0f8c0e5404185b20b4c154883b00fa0102030cb37164647dc99d82271a1d017600a8b8500ba22ec030405d802a01745c24059976600ec0158059086901863ad805b0d9e1ecc3a9841d0fea0a2415840599d5e009401f810700ba1cac5688ad500b20e8c566884107c6323c38c405985a60aa42a885c913ee0164020806d1076018403ec32f027604f464486d31389018600480252996495442e89d913a624fc619872b2132499c0458ad1159e214c2d1861680bb1d6c02d80438d9e1ecc3a9855127a21fdc04e901a808317242a889f700be168401c810d0742030a01dc43500562ecc01f82d3017100ae00a8eaf007e010c5c28b8715b600ac01d916f108203dc00a8b85166e391c4ec802513a630cc0bc89df11ae2594651893f108216c45c186ff0aea1a0c2a889f716b2157c32f8c1700820174305827509860f42020c04103de0a8c68482ef08660afc0d488f50179017600a8009166e2e14509855f0cbe2a0c60b91f700ba183409385dd044e051c219405d802a0024394879f004a197c1438ca50abe05e45c28a13061a0c24a1e89010212143428e8b810032039201dcb83086a00545c280b90bfe415c6cc82af13a6377c619879f0e522d62015c01500122e0c5c28a130dfe009401f875b00b61cbc5ac855f0cbe10d406d8551166e45bc02e803b09e6139c7aa802a80bb196459b8adb049e07bc158807d1f222c8a01dc0090cbe)))) (q (q (ReplayFast.packedGroup 6 0x278a034c001000e10d40348005116a01640ae400f99121c846ef818b055a0abc029800f0a0e1502034c43500d2001a03ec00106b21b1c07e942b05ad01a645a805900a20572033c7bb04f10196000800d0592033c1ad8063874228ba00ec00100c201442e882c906b20e8441d81df00b617fc00e82b70072148c08f80850b4e0d8a030c00105920d641d0883b0d9e1f8407780bf093e00cc08f405d800201441648359074220ec0068959185a03bc1008267030d014600082c901460f4a010c001115a0b241ac8405007a321c010828b137a122c5e0809b0aca123c81d80750532129434e889e800f04e4003813e808f000401a88ad190e008424580510c62152c2e480451f6e1a9a01ac0010922033c2e68cc10b42035c23080470599001e00381b6805700d400f4007800e10d4846818102b9001e015908d000e10d402b81810456084202bc8a90002173c2a882c902b60d6c0bf942b27ea0fa47ef802f03aa1ac2003d08d0056008c2cf8025084a03c401b80570d06034c0c0855100fe4714003805d15ba09345878b4b16b60b0430380df00c2242c4a3898b07e20c5406e851b068e089448d80ff020202d40d540618002167c0c0807f115630d40b2857d0d6611d4a1593f50dea38a402982a71bf9017603f80250e4a2b7c5668ad315aa1af41608607038e037c23a8067039d015e846803700ae1c9456085c516e9015e846803700ca2b6201bc001004e0012015c1b7005608cc02e802ba2ca00ac8468057006e060421d405780ae00ac012806100c61d3c078872524fa2b4c303925880c7015c846806301e2096c392818115b1018e015874e80c308ac27a908c80bb1c8c09f405780ae10ec39282b500af42341de8434806f00945928b3924822dd41c98345031e3eb2015c001005600dc42080051c92045a01bc435005642340d3800106b20b240638e890916014424980450b9200e4235402b8002423421a8037005600fc21a405583ce280a01fc0010b5a0d640138039007e013c1e081c318461214200849d096d00fe0008027007216b445a879509164f441a0848f055a12dc1a48176806f0604846403580020b241ac8e890916124c3ca8027191615340e4402b800a057200fc0270ba200e418c8001004e00e41ac8e290916452c0e186cb090a12f4276801f0de9009e00083590592056c10d402180020d64164804d07824d546dc401f8fe2061a00dc0010b920cd2004c2dd00030024000801b022a2bea004c00900560004005401d9bda02743038b468037000400488750056002e00681a6801304e409f800180023aa4000806325be00047538009001622d405e8059007d002e0008ea9000221d4579827f0002002475388750132009441d833302f62ba416880551f82085497586d107a500260a8887500030094004843500160e6c000400b886a017403480010b3e008c09680090306006c9de88410746099415c800a8037060c0048001025a008c2cf801124aa03c415d884100170e5493286bd0e4a024c569400980120004096859f00ba10d400e8041024e157c00580db0f7620dc05380a5040e125c00d8109039616f40d1400b8b3e157c45580610046050c4e689470016022c1068108803b10d400081c10039006e2dd86c7210a006a00ec4350012000409680230b3e060c00591c5003a2d6c5a58b0f15822b7430382b9016e037c00f82210452009a00ec07f06ea1af484b801d05721c94003817915a602dc46a8607150d00763928acc803706f445585510b9e39845dd8047054e1132005c1bd115615442e78e61260e2eec02386711b6634ac94640098002034c21a400781e62b02001c1810869000601281830036000410f80010036060c11b8003002a1bfc02e86db000e181c42085b503b9001e03f8aed16862cbc5018b0501660ae432f85ab03fe0f8c49f815f03a63b7c0e840018036060c0038aff16a62c5c0008295159100060038aff0006060c03f801b162e2d4c5b1800106d2017411b86ff086a08145ca80090c964c1a004c0c3057216d404a8607144e00244c58ead1c12038424b8551031a11d469c81c712fe1b144b28459028d002630382b913260594004800a800f060c0ae801b0006060c11b843500ba0814003400b8c0e312c0f2801d074e0232003c07f00ba1bfc36d800b02b2047402081bf01f6049c0a1865f057215442e78e610bfe020c0fa86c30d8a0084003898b12e20c7c22d849701ea06344cb84752041002e42081bd116a01fc2d88265072a3ef498385ff0c9600dc2da8a0715de0ae401a809f128e27940ab800b08be09d439b81ee806f01fc5768b43057200d44f287290f3e4f443ad82750e6e065201acc4b132605946cc80098e66051a000c01b0306000c0ae80f90002259c11780151b5e00d463e865f0cca198c1708265140e2c745778b43006e09641ee80b11292039a000c05d086a08dc104801b1b5e000c0c1807f0012030c57f8b6316a62b945968b95073216d43038001128202544c580b10aa24c1c3258e09092e063423a8d39038e25fc4c386c312ca250c0d782a48013154498385cf1cc2192c2ff8daf00fe00d40ac811d00fa01040df80fb011606840938143011e07d404189471316279436186c50292038c004820a806b31f413280570b6a2c7401a8aee80af2bb401a8b1a8037060c0ae801b00ae) (q (ReplayFast.packedGroup 6 0x21a459e40298002002c0038333004a0074007804d011200fc74380331a3601d403b86c71a3e42c439680290cbe181c1e787dd1a6234e456f80ab08ea1b8c0b840298d8e0adc0144077800e002c0268139006501d65698357156d0136000800500160134032c0e50e5a022a026c001001e013416480070666018c085806500e7150c250848f0319019600082c9000e0ccc031810b00ea20ec6a4800f003a002c0128ea300ca42c45e7872d02d619545698adf0c2237fa032c001009a056c5bc8b5f01d633a4250945a80c7002c030800b027d013600082c90916013495c40619c9243ca019c9a11589007600080070016003c0068e4904ee2b72007cbb30017002c0078bb7000d003e00080850017002c0038333001e178400e803300023f8405185510b9e02fc68c81b301da030408c4033800e003c005801d0bc2025c1f980250002028c164883b066615442e780ef017e0e8456181b301da065c1ec81190d5203042ff849f0e221f843cf81d710f900760058007001e0fcc09a801d00020b241998d53011e025c2f080a31faa20ec0128065285606b407780bf012a00bc10b8ac301da06241a9838f05f60ac41ec8119051a07cc257401d8002001c00783330016025c7ea83f30bc20b2400e80cf00c5007604a83530e562cda007c00b003a01f400580070666007403c802d0072000441d8061001e01cc201811f184600cc240849f1a1900760058007003a0144044401d80ee007c08380770016001c03c80150126174401c80011076007429189d9023e328c06c872b27f22b4a03cc051001501de00580070666014401680d700ed002e003800b176e002c003807907e6025c000800709d617841648333004a42340f187251fc24fd42a885cf28562b445678053005e032c0dc816d02fa1aa4975864b1bca1d6c7f340999faa16d426682e080f3002c0038079012f04841a9808a80f3001c00583f31faa01e404a83531e9502565688ad9084e2b4a03cc0070bc200d4846403f82120d5c045400b8002001c0058079007e4232049cadb06ae2afa044cae506ae2b2203cc07900020216005800680f300ac846401595b20d5c55e400b800a3a1a003c00b00f2001c006801480f3002c0834059916a016203bc00106b2043c014406980ee027201ec001115a0d64202803d033a3862014c00110761a5a005c0070052002c0344071800220dc2cf86c70f8a02446ea93d30e222664250849f086d015600086c71076015415b821503f64f4c718807880d300a45d940558c32000201dc0a9165100b641d82528053001c21a8069073600ec0ae80710eb600ec034808512ce10d42a885cf012600a4420807f000e1bfc01282e104ca0e5404a8cf9058228f47a989d913a6059c092898312921b0c36280551d3e37e4111802c805310d42a88069010a00ec00380710b9e1d6c04486c70f2a0e5c32583110052210401282e1012a3f9c1c08b628113009442082e104ca02540448cf913b2252468e85a51f11024e3ad89670ee6025c04980990139025e70f87730eb60e5c32588410113009417080951fce3a02038c03b02ba001c21a8069008600ec04289670aa2173c038808f013e0222047c0010d8e4fd2044c967004a016c42082e104ca023c04a85ff147a3a0414f8d3b10f901c600084350b9e001c07c8069008600ec04289670aa21a0c01280970d8e50ac74b8dd11a32014c0fd81450112029403f80710bfe21041708265072a0254053839319f20b047a9815313b2065409189830d861b140d480550539029e01282e104ca0e5404a83930582314c4ec89d302ea253c39a80ba80e300040dc80c10d5201c415887f7191203a4095811905ea05ba038c07500e20dfa052c38d056e084c197409792ce025c04fc09320fa02664e98e8118662a0c7c4409780b60e34420808f800e0b84132808f0d5206cc64487f7053e28f404aca3f1635023e1888c890fee0a7c51e93b280ef0734303811a807700040428069086a1544003800d0b9227dc701808f0076062c03b803906ca017c2468301017101de000807704de09c480340778002415c16f805280770004003843500d20214047803b001a016c2a885c913ee380c4b38025011a00e41b2805f13a2043c24680950fee1c2c41080770b1a102c1c78841012e16f44e98ab5186602ba04ac0010aa217244fb8e030132000482b8095041d023600085510b9227dc701800d004a026c3fb879f191206cc052809f0bfe023204fc0010b92006c35481f70c96027c80340a5800206cc2e4905705be1aa4029864b0322107c04fc38f19523a0204dc001019e15442e489f71c064f9c82b90ed012b0ac400d8817198500ee00085510b9227dc70182a905a6345c00d923f0b2e01140fb8365007612346aa8fdf062209a45bb408f811e0254021409984d2099c6aa409580021ecc36785510b9227dc3bb8e1f1a2e205c3d180ef06e64342047c0010b920aa468b8e1f0085021621a8007010a023c0ae40938c0e0282047c001000e01a4164883b086a154401280a30b9e0d6c05f83a100e206cc26b80ed07b2370408c86a9018217fc24f8d190fc236ec02d879f011b21f4740408580020b2441d85510b92019401c805f13a2148c04190570b1216549f38e8f10421c143fb408380021724164883b0aa2006c369821528f2367432186a9107e) (ReplayFast.packedGroup 5 0xbfc000402785960002012c3ad0001008617a8000803b07dc000401586b60002009c00b000e00440ed908c802303dc0058023000a001c008891e8017001c002800b002a173c2a8801d002600d4010401d80021b1c0478d1928563f8c02980cb059a04c400e87b3254d007600086c728563f8c047801d254d00860028bb70469007600087730d923bdc0488112802b001c002800b001e004e000815b28560ed2005c1070016004c0028bb7002a2102009d08d0002033c002800b002615442e780070596026c4fb801d20ae18c474791b300861fdc3fe81f700b632243528699011a04dc07483d90331007600080cf0b9e0b2c16f923f029a3f8c8d98817201e0a5a00ac0490141004e002800b001f2edc21a400b8002001c1ad908d065a20ec05f840d09ad002604a8ad4800b000400382cb075a0d7c004938308ae0bfc02780c1000a167c0978c4707fe050427181b10296111a002c001000e0014000800b006e00260038009001e00041af83ad0b3e311c1ff84e3201e052c1828447019606c40f6400f8002001c00780058bae0012007c0010012002e003813d000a00041af83ad07f211240a581f08013000400280512119001e003800f0bc20024000800f0016167c0038333003a2edc04b82c902b6008403b860701320054026803b00c21cb40098ad100d20e4c4ec80ad130602ac17f819b00e23b9423a81d8802b0004003800f004201dc00e8bb702b60b2404b800b0b3e0ccca158fe127ea00bc1c78f6713b2328c00a805700490056000883905920052012c001000e003c010833300162edc04c8fd510720b242cf802509d63dc439280d91efa2b62010c035003b2ecc0008007001e002c5db883905920ccc846832d002b02fc07784171585003e0058007001e3a1c00e801501a600f40238020802b00a40008009000e0ccc005800f1d0e007400f859f007e0054301802500ea16dc03f8027131630d462581c50afa37b435984750eb6004c1184029800e003c743801d003e00cc0068138804f0004003800f002a002c7438c8701b2167c0f0808106ae2b5200fc01f001a00aa00ec00b000e003c743801d01a62eca00ec007001e024c0058e87007e005400e872700650076000859f0c06321c06c802303be276465181e12131003e00080050002003c0ad800b10720b246a48c87000e0ccc00e90e921ce021a00ec1a5004e003e00080051766002c033908c8017000403c8063000e00a45db85e1001e056c00e80770016013404b83f3004a02647ea85570e5a2b441ef839300fa27940c98c4b0c0e381c02a8ade80fb30a4541805480f300a400389f5163101de2668b2e809b))) (q (q (ReplayFast.packedGroup 4 0x316a004c007004a00041598068800b008c0038009055201b4012800503fa0cdc1a887a480230004003910303e200ec06a900f0055003e00380270d9e000441d8071048a0854016842102c60084099400b8d9e1ecca3590570b92006c29180188013002400340058552009c0128005107a004c03c900f0015002601382a9009600c40248055070e403c028804f063a01e2002c02503e2403c03040018002019400280010066145400780090002001c013801500ea20ec5d9801100d6018c01a85030de6063400b80731b962b0a008c00f0002001c03a8bb31bb201da007c00103490026002800f000a00040868007006600446068009179e1cb48588b3d084e2d3a01ac40d00a500ce01a80011765004e01382a9104100462078839133e01bc0298dd280171b5c1eb4001800e004c0058023000a0044454807b102a173c2a8800128561e5402480330372019c3588161007900060bf800080f3101c0004077876a000203ac0a3000101c6081800080d7354c000406982e20002033c2cd0001018e9c1800080c330b4000405780d6000202acd830001014e26b800080a33554000404f85fa0002026cd1b000101267f18000808f3fcc00040439fca000201eca05000100ee1ac8000806f0344000403381960002017c303000100ae18280008053) (ReplayFast.packedGroup 3 0xe40018007004e00240028365001e17242a8805f13ee12340248043005200dc2c68057003a0112002c00100121784002805b1d022ecc01c8003000e009c00785c900be148c23a848d010601242ff85951b32210401789d9020a07a44d592670d6e1bb2007c0010012002e2f0843480132ecc0008003000e009402c805d2a3900160008005238a091c0028001001100165d98003000200e4003800f000a3a1c00584348007005400180010bc208d200ac001000600268e280091081000e0d28015211a00042f08002802b423400081a50302007ca8e4009800200247434013800e0094000883b0076011c034804d018a)) (q (ReplayFast.packedGroup 2 0x19400280030002042409083551ae20102001c009000600140038001007e0ebc4748c7d018500260838005800200247438003019a0012004c0050006002400083af0026091a004c003001a00160018001000e2ecc00288e903b6002a002c001000a4714123800500024714a8d8007004a0042002cbb30002) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438090 : (runProg 6 (evenMask 217) (s2438090,get4 s2438090 0) p2438090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h58 h60 h64 h84 h100 h107 h122 h125 h188
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438090 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2920 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z894 u84 84),Z3914,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1565,Z2330⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3235 u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1126 7),Z3989,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1720 100),(R Z2434 u107 107)⟩,⟨⟨Z552,Z3424,Z552,Z552⟩,⟨(R Z1319 u122 122),Z4063,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1946 70),(R u52 Z2597 52)⟩,⟨⟨(R u7 Z703 7),Z3708,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1468,Z4148,Z1468,Z1468⟩,(R Z2141 u58 58),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z955 52),Z3932,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1585,Z2357⟩,⟨⟨(R u65 Z405 65),(R Z3263 u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1168,Z4007,Z1168,Z1168⟩,(R u100 Z1778 100),Z2473⟩,⟨⟨Z590,Z3491,Z590,Z590⟩,⟨Z1357,Z4082,Z1357,Z1357⟩,(R u71 Z1988 71),(R u52 Z2651 52)⟩,⟨⟨Z751,Z3758,Z751,Z751⟩,Z1493,(R Z2169 u122 122),Z2808⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z3953,Z1043,Z1043⟩,Z1624,Z2377⟩,⟨⟨Z450,Z3317,Z450,Z450⟩,⟨(R u57 Z1229 57),Z4026,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1854,(R u57 Z2503 57)⟩,⟨⟨(R Z628 u69 69),Z3569,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1383,Z4101,Z1383,Z1383⟩,(R u100 Z2038 100),Z2729⟩,⟨⟨Z787,Z3833,Z787,Z787⟩,Z1519,Z2236,Z2840⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3183 u58 58),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z3971,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2395⟩,⟨⟨Z490,Z3376,Z490,Z490⟩,⟨Z1272,(R Z4044 u84 84),Z1272,Z1272⟩,(R Z1901 u69 69),(R u52 Z2545 52)⟩,⟨⟨(R u70 Z668 70),Z3616,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1423 u84 84) u124 124),(R Z4130 u107 107),(R (R Z1423 u84 84) u124 124),(R (R Z1423 u84 84) u124 124)⟩,(R u57 Z2078 57),Z2758⟩,⟨⟨(R u65 Z832 65),Z3880,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1540,Z2302,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2924 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,(R Z3920 u107 107),Z900,Z900⟩,Z1570,Z2336⟩,⟨⟨Z368,Z3243,Z368,Z368⟩,⟨(R u71 Z1139 71),(R Z3995 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2442⟩,⟨⟨Z563,Z3432,Z563,Z563⟩,⟨Z1323,Z4068,Z1323,Z1323⟩,(R u70 Z1951 70),Z2636⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1478 u125 125),Z4153,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2148,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u60 (R u57 Z3002 57) 60),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z967 52),Z3938,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1593,Z2361⟩,⟨⟨Z417,Z3298,Z417,Z417⟩,⟨Z1191,Z4013,Z1191,Z1191⟩,(R u100 Z1827 100),Z2483⟩,⟨⟨(R Z602 u5 5),Z3510,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1370,Z4086,Z1370,Z1370⟩,(R u71 Z1997 71),(R u52 Z2660 52)⟩,⟨⟨Z761,Z3763,Z761,Z761⟩,Z1500,Z2193,Z2817⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3112 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),(R Z3959 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2381⟩,⟨⟨Z457,Z3321,Z457,Z457⟩,⟨(R u121 Z1246 121),Z4031,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1875 u5 5),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z638 6),Z3575,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4116,Z1387,Z1387⟩,Z2045,Z2738⟩,⟨⟨Z792,Z3841,Z792,Z792⟩,Z1525,(R u100 Z2260 100),Z2845⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3204,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z501,Z3384,Z501,Z501⟩,⟨(R Z1292 u58 58),Z4049,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1918 6),(R u52 Z2554 52)⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1428,Z4134,Z1428,Z1428⟩,(R u121 Z2096 121),Z2767⟩,⟨⟨Z845,Z3885,Z845,Z845⟩,Z1545,Z2307,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z3924,Z935,Z935⟩,Z1575,Z2341⟩,⟨⟨(R u1 Z377 1),Z3247,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1148 71),Z3999,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1733 100),(R Z2459 u64 64)⟩,⟨⟨Z569,Z3443,Z569,Z569⟩,⟨Z1344,Z4072,Z1344,Z1344⟩,(R u7 Z1965 7),(R Z2641 u116 116)⟩,⟨⟨(R u71 Z727 71),Z3725,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1482,Z4158,Z1482,Z1482⟩,Z2156,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3012 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),(R Z3945 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u64 64),Z2366⟩,⟨⟨Z431,Z3305,Z431,Z431⟩,⟨(R Z1210 u84 84),Z4017,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u100 Z1838 100),Z2487⟩,⟨⟨Z612,Z3522,Z612,Z612⟩,⟨Z1374,(R Z4092 u107 107),Z1374,Z1374⟩,(R u71 Z2003 71),Z2704⟩,⟨⟨Z771,Z3810,Z771,Z771⟩,Z1510,Z2223,Z2829⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3122 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1060 6),Z3963,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2386⟩,⟨⟨Z466,Z3328,Z466,Z466⟩,⟨(R u121 Z1255 121),(R Z4035 u84 84),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z647 6),Z3591,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u60 Z1391 60),Z4121,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u100 Z2054 100),(R Z2747 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3868,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1530,(R (R Z2272 u107 107) u124 124),Z2850⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3208 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),(R Z3981 u84 84),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1685 65),Z2416⟩,⟨⟨(R Z522 u107 107),Z3390,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1300,Z4054,Z1300,Z1300⟩,(R u6 Z1924 6),Z2574⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,⟨Z1454,Z4139,Z1454,Z1454⟩,(R u121 Z2109 121),Z2776⟩,⟨⟨Z860,(R Z3905 u84 84),Z860,Z860⟩,Z1550,Z2317,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2938 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z945 u84 84),Z3928,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1581,Z2346⟩,⟨⟨(R u65 Z396 65),(R Z3258 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1155 71),Z4003,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2464⟩,⟨⟨Z576,Z3470,Z576,Z576⟩,⟨Z1353,Z4077,Z1353,Z1353⟩,(R u7 Z1974 7),(R Z2645 u116 116)⟩,⟨⟨Z735,Z3739,Z735,Z735⟩,⟨Z1488,Z4164,Z1488,Z1488⟩,Z2165,Z2803⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u121 Z3038 121),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1035,Z3949,Z1035,Z1035⟩,Z1618,Z2371⟩,⟨⟨Z440,(R Z3312 u124 124),Z440,Z440⟩,⟨(R u57 Z1220 57),(R Z4022 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R u100 Z1849 100) u116 116),(R u57 Z2496 57)⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,⟨(R u60 Z1379 60),Z4096,(R u60 Z1379 60),(R u60 Z1379 60)⟩,Z2013,Z2713⟩,⟨⟨Z778,Z3824,Z778,Z778⟩,Z1514,(R u60 Z2229 60),Z2836⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3178,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z3967,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨Z474,Z3341,Z474,Z474⟩,⟨(R u121 Z1261 121),(R Z4040 u84 84),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1890,Z2537⟩,⟨⟨(R u6 Z653 6),Z3611,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1402,(R Z4125 u107 107),Z1402,Z1402⟩,(R u57 Z2070 57),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z824 65),Z3876,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2289,Z2858⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3231,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1116 7),Z3985,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,(R Z2429 u107 107)⟩,⟨⟨Z527,Z3417,Z527,Z527⟩,⟨Z1309,Z4058,Z1309,Z1309⟩,(R u70 Z1938 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1460,Z4143,Z1460,Z1460⟩,Z2124,Z2783⟩,⟨⟨Z878,Z3910,Z878,Z878⟩,Z1561,(R Z2326 u125 125),Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2921 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z895 u84 84),Z3917,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1566,Z2332⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3236 u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1127 7),Z3990,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1721 100),Z2435⟩,⟨⟨Z555,Z3425,Z555,Z555⟩,⟨(R Z1320 u122 122),Z4064,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1947 70),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z704 7),Z3710,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1471,Z4149,Z1471,Z1471⟩,(R Z2142 u58 58),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2999,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z958 52),Z3935,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1586,Z2358⟩,⟨⟨(R u65 Z409 65),Z3292,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1174,Z4008,Z1174,Z1174⟩,Z1784,Z2476⟩,⟨⟨Z596,Z3495,Z596,Z596⟩,⟨Z1360,Z4083,Z1360,Z1360⟩,(R u71 Z1991 71),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨Z755,Z3759,Z755,Z755⟩,Z1494,Z2171,Z2811⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z3106 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1045,Z3954,Z1045,Z1045⟩,Z1626,Z2378⟩,⟨⟨Z451,Z3318,Z451,Z451⟩,⟨(R u57 Z1231 57),Z4027,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,(R u57 Z2505 57)⟩,⟨⟨(R Z631 u69 69),Z3570,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u60 Z1384 60),(R Z4113 u107 107),(R u60 Z1384 60),(R u60 Z1384 60)⟩,Z2039,Z2730⟩,⟨⟨Z789,Z3835,Z789,Z789⟩,Z1520,(R u60 Z2239 60),Z2841⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z3972,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨Z493,Z3378,Z493,Z493⟩,⟨Z1275,(R Z4046 u84 84),Z1275,Z1275⟩,Z1905,Z2547⟩,⟨⟨(R u70 Z670 70),Z3619,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1425 u84 84) u124 124),(R Z4131 u107 107),(R (R Z1425 u84 84) u124 124),(R (R Z1425 u84 84) u124 124)⟩,(R u57 Z2080 57),Z2761⟩,⟨⟨(R u65 Z834 65),Z3881,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1541,Z2303,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2925 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z3921,Z903,Z903⟩,Z1571,Z2337⟩,⟨⟨(R u1 Z370 1),Z3244,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1142 71),(R Z3996 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,Z2448⟩,⟨⟨Z564,Z3433,Z564,Z564⟩,⟨Z1325,Z4069,Z1325,Z1325⟩,Z1952,Z2637⟩,⟨⟨(R u71 Z721 71),Z3718,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1479 u125 125),Z4154,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2150,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u60 (R u57 Z3003 57) 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z3942,Z972,Z972⟩,Z1599,Z2362⟩,⟨⟨Z421,Z3299,Z421,Z421⟩,⟨Z1193,Z4014,Z1193,Z1193⟩,(R u100 Z1829 100),Z2484⟩,⟨⟨Z607,Z3517,Z607,Z607⟩,⟨Z1371,Z4088,Z1371,Z1371⟩,(R u71 Z1999 71),(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z763,Z3778,Z763,Z763⟩,Z1502,Z2194,Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3116 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),(R Z3960 u107 107),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1636,Z2382⟩,⟨⟨Z459,Z3323,Z459,Z459⟩,⟨(R u121 Z1249 121),(R Z4032 u84 84),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1879,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z641 6),Z3578,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u60 Z1388 60),Z4117,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u100 Z2048 100),Z2739⟩,⟨⟨(R u1 Z795 1),Z3854,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1526,Z2262,Z2846⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3205 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1681 65),Z2410⟩,⟨⟨Z503,Z3385,Z503,Z503⟩,⟨(R Z1293 u58 58),Z4050,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1920 6),(R u52 Z2557 52)⟩,⟨⟨(R u70 Z677 70),Z3635,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1450,Z4135,Z1450,Z1450⟩,(R u121 Z2098 121),Z2768⟩,⟨⟨Z847,Z3886,Z847,Z847⟩,Z1546,Z2309,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u57 Z2929 57) u58 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z3925,Z937,Z937⟩,Z1576,Z2342⟩,⟨⟨(R u1 Z379 1),Z3255,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1150 71),Z4000,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,(R Z2460 u64 64)⟩,⟨⟨Z572,Z3445,Z572,Z572⟩,⟨Z1345,Z4073,Z1345,Z1345⟩,(R u7 Z1967 7),(R Z2642 u116 116)⟩,⟨⟨(R u71 Z729 71),Z3733,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1485,Z4160,Z1485,Z1485⟩,Z2158,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3013 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1031,(R Z3946 u84 84),Z1031,Z1031⟩,(R Z1613 u64 64),Z2367⟩,⟨⟨Z433,Z3306,Z433,Z433⟩,⟨(R Z1212 u84 84),Z4018,(R Z1212 u84 84),(R Z1212 u84 84)⟩,(R (R u100 Z1846 100) u116 116),Z2488⟩,⟨⟨Z613,Z3524,Z613,Z613⟩,⟨Z1375,Z4093,Z1375,Z1375⟩,(R u71 Z2004 71),Z2706⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,Z1511,Z2224,Z2833⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3123 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z3964,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2387⟩,⟨⟨Z468,Z3333,Z468,Z468⟩,⟨(R u121 Z1257 121),(R Z4037 u84 84),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1884,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z648 6),Z3593,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u60 Z1393 60),Z4122,(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2061,(R Z2748 u125 125)⟩,⟨⟨(R u1 Z808 1),Z3873,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1531,Z2276,Z2855⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3209 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,(R Z3982 u84 84),Z1105,Z1105⟩,Z1687,Z2418⟩,⟨⟨(R Z524 u107 107),Z3412,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨Z1301,Z4055,Z1301,Z1301⟩,(R u6 Z1925 6),Z2586⟩,⟨⟨(R u7 Z688 7),Z3661,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1456,Z4140,Z1456,Z1456⟩,(R Z2112 u107 107),Z2780⟩,⟨⟨Z863,(R Z3906 u84 84),Z863,Z863⟩,Z1552,Z2320,(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2942 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z947 u84 84),Z3929,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1582,Z2348⟩,⟨⟨(R u65 Z399 65),(R Z3259 u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1156 71),Z4004,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1769 u36 36),Z2467⟩,⟨⟨Z578,Z3472,Z578,Z578⟩,⟨Z1354,Z4079,Z1354,Z1354⟩,(R u7 Z1976 7),Z2646⟩,⟨⟨Z739,Z3746,Z739,Z739⟩,⟨Z1490,Z4167,Z1490,Z1490⟩,(R Z2166 u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3040 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z3950,Z1037,Z1037⟩,Z1620,Z2372⟩,⟨⟨Z442,(R Z3313 u124 124),Z442,Z442⟩,⟨(R u57 Z1223 57),Z4023,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u100 Z1850 100) u116 116),(R u57 Z2497 57)⟩,⟨⟨Z622,Z3563,Z622,Z622⟩,⟨Z1380,Z4097,Z1380,Z1380⟩,Z2025,Z2719⟩,⟨⟨Z781,Z3825,Z781,Z781⟩,Z1516,Z2230,Z2837⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3179 u58 58) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z3968,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1656 1),Z2392⟩,⟨⟨Z478,Z3372,Z478,Z478⟩,⟨Z1263,(R Z4041 u84 84),Z1263,Z1263⟩,Z1892,Z2541⟩,⟨⟨(R u70 Z661 70),Z3613,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1404,(R Z4126 u107 107),Z1404,Z1404⟩,(R u57 Z2072 57),Z2753⟩,⟨⟨(R u65 Z826 65),Z3877,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1535,Z2297,Z2859⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3232 u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1118 7),Z3986,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R Z2430 u107 107)⟩,⟨⟨Z540,Z3418,Z540,Z540⟩,⟨Z1312,Z4059,Z1312,Z1312⟩,(R u70 Z1940 70),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1462,Z4145,Z1462,Z1462⟩,Z2130,Z2784⟩,⟨⟨Z880,Z3911,Z880,Z880⟩,Z1562,(R Z2327 u125 125),(R Z2910 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2922 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z897 u84 84),Z3918,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1567,Z2334⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3237,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1129 7),Z3993,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1722 100),Z2436⟩,⟨⟨Z556,Z3427,Z556,Z556⟩,⟨(R Z1321 u122 122),Z4066,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1949 70),Z2632⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1476 u125 125),Z4151,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2143 u58 58),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u60 (R u57 Z3000 57) 60),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z961 52),Z3936,(R u52 Z961 52),(R u52 Z961 52)⟩,Z1587,Z2359⟩,⟨⟨(R u65 Z411 65),Z3293,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1181,Z4011,Z1181,Z1181⟩,(R Z1798 u107 107),Z2477⟩,⟨⟨Z599,Z3498,Z599,Z599⟩,⟨Z1365,Z4084,Z1365,Z1365⟩,(R u71 Z1993 71),(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨Z758,Z3760,Z758,Z758⟩,Z1497,Z2177,Z2814⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3110 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,Z3957,Z1048,Z1048⟩,Z1628,Z2379⟩,⟨⟨Z453,Z3319,Z453,Z453⟩,⟨(R u57 Z1234 57),Z4028,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,(R u57 Z2506 57)⟩,⟨⟨Z633,Z3572,Z633,Z633⟩,⟨(R u60 Z1385 60),Z4114,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u100 Z2042 100),Z2733⟩,⟨⟨Z790,Z3837,Z790,Z790⟩,Z1522,(R u60 Z2242 60),Z2843⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3198,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2398⟩,⟨⟨Z495,Z3380,Z495,Z495⟩,⟨Z1281,(R Z4047 u84 84),Z1281,Z1281⟩,(R u6 Z1909 6),Z2548⟩,⟨⟨(R u70 Z673 70),Z3620,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1426 u84 84) u124 124),Z4132,(R (R Z1426 u84 84) u124 124),(R (R Z1426 u84 84) u124 124)⟩,(R u57 Z2081 57),Z2762⟩,⟨⟨(R u65 Z835 65),Z3882,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1543,Z2304,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3922,Z907,Z907⟩,Z1572,Z2339⟩,⟨⟨(R u1 Z373 1),Z3245,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1730 100),(R Z2456 u64 64)⟩,⟨⟨Z567,Z3437,Z567,Z567⟩,⟨Z1328,Z4070,Z1328,Z1328⟩,Z1958,Z2638⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1480 u125 125),Z4156,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2152,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3010 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z3943,Z1004,Z1004⟩,(R Z1609 u64 64),Z2363⟩,⟨⟨Z424,Z3300,Z424,Z424⟩,⟨Z1198,(R Z4015 u84 84),Z1198,Z1198⟩,(R u100 Z1830 100),Z2485⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,⟨Z1372,Z4089,Z1372,Z1372⟩,(R u71 Z2000 71),(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z768,Z3803,Z768,Z768⟩,Z1508,Z2195,Z2821⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3117 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1056 u69 69),Z3961,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,Z2383⟩,⟨⟨Z460,Z3325,Z460,Z460⟩,⟨(R u121 Z1251 121),(R Z4033 u84 84),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1880,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z642 6),Z3579,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4118,Z1389,Z1389⟩,(R u100 Z2049 100),Z2742⟩,⟨⟨(R u1 Z798 1),Z3861,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1528,(R u100 Z2264 100),Z2847⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3206 u122 122) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨Z506,Z3386,Z506,Z506⟩,⟨(R Z1294 u58 58),Z4052,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1921 6),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3641,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1451,Z4136,Z1451,Z1451⟩,(R u121 Z2100 121),Z2770⟩,⟨⟨Z854,Z3902,Z854,Z854⟩,Z1547,Z2311,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2936 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z3926,Z939,Z939⟩,Z1578,Z2343⟩,⟨⟨(R u1 Z383 1),Z3256,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1152 71),Z4001,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,(R Z2461 u64 64)⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨Z1346,Z4075,Z1346,Z1346⟩,(R u7 Z1968 7),(R Z2643 u116 116)⟩,⟨⟨(R u71 Z730 71),Z3735,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1486,Z4161,Z1486,Z1486⟩,Z2161,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3015 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,Z1615,Z2368⟩,⟨⟨Z434,Z3310,Z434,Z434⟩,⟨(R Z1214 u84 84),Z4019,(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u100 Z1847 100),(R u57 Z2490 57)⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,⟨Z1376,Z4094,Z1376,Z1376⟩,Z2005,Z2707⟩,⟨⟨Z775,Z3818,Z775,Z775⟩,Z1512,(R u60 Z2226 60),Z2834⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3124 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1067 6),Z3965,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2388⟩,⟨⟨Z469,Z3337,Z469,Z469⟩,⟨(R u121 Z1258 121),(R (R Z4038 u84 84) u107 107),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1886,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z650 6),Z3596,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u60 Z1394 60),(R Z4123 u107 107),(R u60 Z1394 60),(R u60 Z1394 60)⟩,Z2064,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,Z2280,Z2856⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z3210 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,Z1693,Z2422⟩,⟨⟨(R Z525 u107 107),Z3413,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,Z1926,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3666,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1457,Z4141,Z1457,Z1457⟩,Z2117,Z2781⟩,⟨⟨Z868,Z3907,Z868,Z868⟩,Z1553,(R Z2323 u125 125),(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z949 u84 84),Z3930,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1583,Z2351⟩,⟨⟨(R u65 Z402 65),(R Z3260 u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1158,Z4005,Z1158,Z1158⟩,(R u100 Z1773 100),Z2468⟩,⟨⟨Z579,Z3473,Z579,Z579⟩,⟨Z1355,(R Z4080 u107 107),Z1355,Z1355⟩,(R u7 Z1977 7),(R u52 Z2648 52)⟩,⟨⟨Z745,Z3749,Z745,Z745⟩,Z1491,(R Z2167 u122 122),Z2805⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3050 u107 107) u124 124),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z3951,Z1039,Z1039⟩,Z1621,Z2374⟩,⟨⟨Z443,(R Z3315 u124 124),Z443,Z443⟩,⟨(R u57 Z1225 57),Z4024,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u100 Z1851 100) u116 116),(R u57 Z2499 57)⟩,⟨⟨Z625,Z3564,Z625,Z625⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,(R Z2033 u36 36),Z2721⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,Z1517,(R u60 Z2233 60),Z2838⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3180 u58 58) u64 64),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1658 1),Z2393⟩,⟨⟨Z481,Z3373,Z481,Z481⟩,⟨Z1269,(R Z4042 u84 84),Z1269,Z1269⟩,Z1895,(R u52 Z2542 52)⟩,⟨⟨(R u70 Z664 70),Z3614,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1407,(R Z4127 u107 107),Z1407,Z1407⟩,(R u57 Z2074 57),Z2754⟩,⟨⟨(R u65 Z828 65),Z3878,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1537,Z2299,(R u52 Z2860 52)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3233 u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1120 7),Z3987,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1716 u36 36),(R Z2431 u107 107)⟩,⟨⟨Z550,Z3420,Z550,Z550⟩,⟨(R Z1317 u122 122),Z4061,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1941 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z700 7),Z3696,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1465,Z4146,Z1465,Z1465⟩,(R Z2138 u58 58),Z2785⟩,⟨⟨Z889,Z3912,Z889,Z889⟩,Z1563,(R Z2328 u125 125),(R Z2911 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2923 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,(R Z3919 u107 107),Z898,Z898⟩,Z1569,Z2335⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3242,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1130 7),Z3994,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1724,Z2440⟩,⟨⟨Z559,Z3428,Z559,Z559⟩,⟨Z1322,(R Z4067 u107 107),Z1322,Z1322⟩,(R u70 Z1950 70),Z2633⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1477 u125 125),Z4152,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2147,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u60 (R u57 Z3001 57) 60),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z964 52),Z3937,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1588,Z2360⟩,⟨⟨(R u65 Z412 65),Z3294,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1186,Z4012,Z1186,Z1186⟩,(R u100 Z1826 100),Z2482⟩,⟨⟨(R Z601 u5 5),Z3505,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1369,Z4085,Z1369,Z1369⟩,(R u71 Z1994 71),(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨Z760,Z3762,Z760,Z760⟩,Z1499,Z2191,Z2815⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3111 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z3958,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2380⟩,⟨⟨Z454,Z3320,Z454,Z454⟩,⟨(R u57 Z1235 57),Z4030,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z635 6),Z3574,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4115,Z1386,Z1386⟩,(R u100 Z2043 100),Z2736⟩,⟨⟨Z791,Z3840,Z791,Z791⟩,Z1523,(R Z2245 u36 36),Z2844⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3200,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),Z2399⟩,⟨⟨Z496,Z3382,Z496,Z496⟩,⟨(R Z1291 u58 58),Z4048,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1915 6),(R u52 Z2553 52)⟩,⟨⟨(R u70 Z674 70),Z3632,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1427 u84 84) u124 124),Z4133,(R (R Z1427 u84 84) u124 124),(R (R Z1427 u84 84) u124 124)⟩,(R u57 Z2083 57),Z2764⟩,⟨⟨Z840,Z3883,Z840,Z840⟩,Z1544,Z2306,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z921,Z3923,Z921,Z921⟩,Z1573,Z2340⟩,⟨⟨(R u1 Z376 1),Z3246,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1731 100),(R Z2458 u64 64)⟩,⟨⟨Z568,Z3441,Z568,Z568⟩,⟨Z1334,Z4071,Z1334,Z1334⟩,(R u7 Z1962 7),Z2639⟩,⟨⟨(R u71 Z726 71),Z3722,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,Z2154,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3011 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z3944,Z1013,Z1013⟩,(R Z1610 u64 64),Z2365⟩,⟨⟨Z427,Z3304,Z427,Z427⟩,⟨Z1204,Z4016,Z1204,Z1204⟩,(R u100 Z1836 100),Z2486⟩,⟨⟨Z610,Z3521,Z610,Z610⟩,⟨Z1373,Z4091,Z1373,Z1373⟩,(R u71 Z2002 71),Z2700⟩,⟨⟨Z769,Z3806,Z769,Z769⟩,Z1509,Z2196,Z2823⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3118 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z3962,Z1057,Z1057⟩,Z1638,Z2385⟩,⟨⟨Z463,Z3327,Z463,Z463⟩,⟨(R u121 Z1252 121),(R Z4034 u84 84),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1881,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z644 6),Z3589,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u60 Z1390 60),Z4119,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2051,Z2745⟩,⟨⟨(R u1 Z802 1),Z3866,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1529,(R u100 Z2267 100),Z2849⟩⟩,⟨⟨⟨(R u71 Z310 71),(R (R Z3207 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2412⟩,⟨⟨Z512,Z3388,Z512,Z512⟩,⟨(R Z1295 u58 58),(R Z4053 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1923 6),Z2573⟩,⟨⟨Z682,Z3642,Z682,Z682⟩,⟨Z1453,Z4138,Z1453,Z1453⟩,(R u121 Z2107 121),Z2771⟩,⟨⟨Z856,Z3904,Z856,Z856⟩,Z1549,Z2313,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2937 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z3927,Z942,Z942⟩,Z1579,Z2345⟩,⟨⟨(R u1 Z386 1),Z3257,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1153 71),Z4002,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2462⟩,⟨⟨Z575,Z3469,Z575,Z575⟩,⟨Z1347,Z4076,Z1347,Z1347⟩,(R u7 Z1971 7),(R Z2644 u116 116)⟩,⟨⟨(R u71 Z732 71),Z3737,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1487,Z4163,Z1487,Z1487⟩,(R Z2164 u122 122),Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z3036 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,Z1617,Z2369⟩,⟨⟨Z437,(R Z3311 u124 124),Z437,Z437⟩,⟨Z1216,Z4021,Z1216,Z1216⟩,(R (R u100 Z1848 100) u116 116),(R u57 Z2493 57)⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,⟨Z1378,Z4095,Z1378,Z1378⟩,Z2011,Z2712⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,Z1513,Z2227,Z2835⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3158,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1650 1),Z2389⟩,⟨⟨Z472,Z3339,Z472,Z472⟩,⟨(R u121 Z1260 121),(R Z4039 u84 84),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z651 6),Z3602,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u60 Z1395 60),(R Z4124 u107 107),(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u57 Z2067 57),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z821 65),Z3875,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,Z2283,Z2857⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3211,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1113 7),Z3984,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1698,Z2424⟩,⟨⟨(R Z526 u107 107),Z3415,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1307,Z4057,Z1307,Z1307⟩,(R u70 Z1935 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3675,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1459,Z4142,Z1459,Z1459⟩,Z2121,Z2782⟩,⟨⟨Z876,Z3908,Z876,Z876⟩,Z1555,(R Z2325 u125 125),(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3931,Z952,Z952⟩,Z1584,Z2356⟩,⟨⟨(R u65 Z403 65),(R Z3261 u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1163,Z4006,Z1163,Z1163⟩,(R u100 Z1775 100),Z2470⟩,⟨⟨Z580,Z3488,Z580,Z580⟩,⟨Z1356,Z4081,Z1356,Z1356⟩,(R u7 Z1978 7),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨Z749,Z3756,Z749,Z749⟩,Z1492,(R Z2168 u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u60 (R u52 Z3072 52) 60),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z3952,Z1041,Z1041⟩,Z1622,Z2376⟩,⟨⟨Z448,(R Z3316 u124 124),Z448,Z448⟩,⟨(R u57 Z1226 57),Z4025,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,(R u57 Z2502 57)⟩,⟨⟨(R Z627 u69 69),Z3566,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u60 Z1382 60),Z4100,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R Z2034 u36 36),Z2722⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,Z1518,(R u60 Z2235 60),Z2839⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3181 u58 58) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z3970,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨Z484,Z3375,Z484,Z484⟩,⟨Z1270,(R Z4043 u84 84),Z1270,Z1270⟩,(R Z1900 u69 69),(R u52 Z2544 52)⟩,⟨⟨(R u70 Z667 70),Z3615,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1413,(R Z4128 u107 107),Z1413,Z1413⟩,(R u57 Z2076 57),Z2755⟩,⟨⟨(R u65 Z830 65),Z3879,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,Z2301,(R u52 Z2865 52)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3234 u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1124 7),Z3988,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1717 u36 36),(R Z2433 u107 107)⟩,⟨⟨Z551,Z3422,Z551,Z551⟩,⟨(R Z1318 u122 122),Z4062,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨(R u7 Z701 7),Z3707,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1466,Z4147,Z1466,Z1466⟩,(R Z2140 u58 58),Z2786⟩,⟨⟨(R Z892 u84 84),Z3913,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1564,Z2329,(R u57 Z2919 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438090 ok2438090)
