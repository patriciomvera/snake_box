import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2434476 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8892402629997261095088) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 10200743941) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 794709)) (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 16912539772) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171377) (lf 9298167940976811278492)) (node (node (lf 87421443301523) (lf 3424565) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416622121) (lf 12080037940) (lf 35737416622121) (lf 35737416622121)) (lf 5436416071) (lf 130307766132901)) (node (node (lf 14832378013) (lf 3490145) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 6375989319) (lf 132507057873125))) (node (node (node (lf 873787397950718084) (lf 8523833435) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412490009117514285188) (lf 14630469637) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 104576584816600607743361050)) (node (node (lf 270353) (lf 3293455) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 13422960712) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 15101321375)) (node (node (lf 101715094462613) (lf 3211583) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607919) (lf 14227767350) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 13208337187768711561254)) (node (node (lf 10805829787) (lf 3178861) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 15301853284) (lf 35737953443865) (lf 35737953443865)) (lf 62127843434569) (lf 9298240007368016167116))) (node (node (node (lf 1237127) (lf 140754468831420) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 1187847) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148527) (lf 68725718605909)) (node (node (lf 82814444134824463330082835) (lf 3277083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 55531042054213) (lf 123710025212065)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840803) (lf 15704997946) (lf 3959840803) (lf 3959840803)) (lf 129207314768067) (lf 7584161865)) (node (node (lf 87046200935750735069642768) (lf 3539315) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 94905178124558541550665770) (lf 8265082710607389065360) (lf 132507192090831))) (node (node (node (lf 630813) (lf 141303419248833) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 13422878792) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 123709890977949)) (node (node (lf 99516339626131) (lf 3375401) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 138548666662936) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 2214830107) (lf 3178841) (lf 2214830107) (lf 2214830107)) (node (lf 103366442524836) (lf 123158724870216) (lf 103366442524836) (lf 103366442524836)) (lf 14832738507) (lf 130857723322570)) (node (node (lf 3422855203) (lf 3473789) (lf 3422855203) (lf 3422855203)) (lf 35738222026797) (lf 6241820741) (lf 132507192107185)))) (node (node (node (node (lf 548883) (lf 1007715) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 12080021509) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139101174472891) (lf 794649)) (node (node (lf 1302673) (lf 3227913) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 10201735192) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 711652314142883974) (lf 3408183) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62125695672361) (lf 116560312827956) (lf 62125695672361) (lf 62125695672361)) (lf 44535120437257) (lf 129757943210148)) (node (node (lf 8117414157133615939732) (lf 3309923) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 3825655861) (lf 138553095848026) (lf 3825655861) (lf 3825655861)) (lf 14027448519) (lf 139104127639781))) (node (node (node (lf 303109) (lf 2072701) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 121510733373595)) (node (node (lf 1319057) (lf 3522835) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 5570650179) (lf 1843297)) (node (node (lf 101715631349909) (lf 3375425) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607913) (lf 835638) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 7047274597)) (node (node (lf 10671579287) (lf 3211631) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703145) (lf 1032294) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 9298226494919463764140))) (node (node (node (lf 40134926082057) (lf 1153060608667254972) (lf 40134926082057) (lf 40134926082057)) (node (lf 95668720124038) (lf 10201653272) (lf 95668720124038) (lf 95668720124038)) (lf 69823216705567) (lf 68725987057749)) (node (node (lf 84672462880915) (lf 3277089) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 98966247473176) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 141302345474257)) (node (node (lf 102814874558611) (lf 3162443) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579237) (lf 109964048269376) (lf 31339638579237) (lf 31339638579237)) (lf 1679437) (lf 132506789388489)) (node (node (lf 123705863954585) (lf 3424633) (lf 123705863954585) (lf 123705863954585)) (lf 94905178124557991190806554) (lf 6107603027) (lf 131957436039342))) (node (node (node (lf 1417361) (lf 141303352131776) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 14630838362) (lf 101716705222821) (lf 101716705222821)) (lf 11806208975238779568160) (lf 139103053766861)) (node (node (lf 117108525703317) (lf 3162411) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 102265856147496) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 59930430972003)) (node (node (lf 2214830101) (lf 3391835) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 131954818023496) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 129758144315562)) (node (node (lf 6644097059) (lf 3383707) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 121510330671253) (lf 132507191877809)))) (node (node (node (node (lf 1335429) (lf 811059) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 12482723845) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 52233044189267)) (node (node (lf 1433735) (lf 3244301) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 12080783412) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 69825364451407)) (node (node (lf 2214797335) (lf 3359035) (lf 2214797335) (lf 2214797335)) (node (lf 91882494582086001678942224) (lf 12080431156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 61029942616163)) (node (node (lf 4228128799) (lf 3424613) (lf 4228128799) (lf 4228128799)) (node (lf 3825655849) (lf 15705309280) (lf 3825655849) (lf 3825655849)) (lf 14966972619) (lf 139104127639725))) (node (node (node (lf 1351813) (lf 1711436586065559612) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 1916933) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244535) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 3277077) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 15302008932) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 6510338129)) (node (node (lf 828746454143238280) (lf 3547567) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8855301943827363070096) (lf 1032246) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416455883) (lf 62129454243881)) (node (node (lf 14966579351) (lf 3375473) (lf 14966579351) (lf 14966579351)) (node (lf 105565532881064) (lf 138554572243056) (lf 105565532881064) (lf 105565532881064)) (lf 123709085573325) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 1720444884832075870) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061863) (lf 12080701492) (lf 31339370061863) (lf 31339370061863)) (lf 96114251527134608856825886) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3195173) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 1013431976714698912)) (node (node (lf 120407194820755) (lf 3211601) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638464533) (lf 125357211287616) (lf 31339638464533) (lf 31339638464533)) (lf 5436448837) (lf 131957033566408)) (node (node (lf 123708011454621) (lf 3539321) (lf 123708011454621) (lf 123708011454621)) (lf 105015911211163) (lf 6107586579) (lf 13577312605488510992464))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 15301927012) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 123709890928797)) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 119858042454056) (lf 11745452199) (lf 11745452199)) (lf 113812943986883) (lf 59930430971941)) (node (node (lf 6241361941) (lf 3195229) (lf 6241361941) (lf 6241361941)) (node (lf 34638307680279) (lf 123159530176596) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 62129722662989)) (node (node (lf 11476967587) (lf 3506559) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 14295793812) (lf 141303419347153)))) (node (node (node (node (lf 1597575) (lf 25233784888) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 13422362629) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 52232909905947)) (node (node (lf 1695919) (lf 3162383) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 15101321435)) (node (node (lf 2214797333) (lf 3178813) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783085) (lf 12080627764) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035269) (lf 56631493189671)) (node (node (lf 6375596059) (lf 3408231) (lf 6375596059) (lf 6375596059)) (node (lf 4362543157) (lf 15301656676) (lf 4362543157) (lf 4362543157)) (lf 16040845519) (lf 139104396091597))) (node (node (node (lf 188423) (lf 141304224653501) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 16912449541) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 53332555817045)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 1917073) (lf 7315234853) (lf 7315234853)) (lf 55530236715075) (lf 53332555735073)) (node (node (lf 50031738724379) (lf 3227973) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 119859250413626) (lf 3557187603) (lf 3557187603)) (lf 129207314784459) (lf 7584161893)) (node (node (lf 53330676293663) (lf 3482023) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 123709085556937) (lf 69826438291535))) (node (node (node (lf 368657) (lf 14093884496544365527102) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 12483354682) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 105565935583390) (lf 105181121531399715324264476)) (node (node (lf 83418980732527781374738436) (lf 3211559) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 125354526933016) (lf 4228259887) (lf 4228259887)) (lf 125908377247941) (lf 1153045214430625952)) (node (node (lf 981871590655615122) (lf 3277139) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 138551351017536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497029) (lf 131407546245323)) (node (node (lf 8265006124671624773776) (lf 3375485) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 103366643761306) (lf 5704933397) (lf 13577312604388730732592))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 128105521160329) (lf 1917063) (lf 128105521160329) (lf 128105521160329)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 30238650343447) (lf 3309873) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452263) (lf 15704850472) (lf 16040452263) (lf 16040452263)) (lf 927851487757353094) (lf 13134550210374361710628)) (node (node (lf 12684861595) (lf 3211615) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947542) (lf 131955623329876) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449747535) (lf 68726792429645)) (node (node (lf 29139809902627) (lf 1106053) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 14966907031) (lf 141303419314353))))) (node (node (node (node (node (lf 155655) (lf 9445818464107209818288) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 10201636888) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187765) (lf 696393)) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 1032199) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728441) (lf 9298154428528259072156)) (node (node (lf 10268893331) (lf 3473717) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 12684861589) (lf 3514795) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558581) (lf 14630568026) (lf 35737953558581) (lf 35737953558581)) (lf 7449731143) (lf 139104396091627))) (node (node (node (lf 1089541) (lf 8523833403) (lf 1089541) (lf 1089541)) (node (lf 8412526037914533249156) (lf 14630821978) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7084401006900703232156) (lf 104576584825607806998102042)) (node (node (lf 401425) (lf 3326223) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 14227767313) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 14967070927)) (node (node (lf 88520954929289) (lf 3277119) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751766697) (lf 14630469686) (lf 106114751766697) (lf 106114751766697)) (lf 1044945627757707400) (lf 13208364209916567142438)) (node (node (lf 10805829783) (lf 3195245) (lf 10805829783) (lf 10805829783)) (node (lf 4362543145) (lf 1917030) (lf 4362543145) (lf 4362543145)) (lf 62128917192783) (lf 9298240007368016167084))) (node (node (node (lf 1368199) (lf 140754468700348) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 1105937) (lf 783718705347707014) (lf 783718705347707014)) (lf 34638576148511) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3178785) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 1032209) (lf 15906218155) (lf 15906218155)) (lf 55531042086981) (lf 141302345490641)) (node (node (lf 10404369013426501156891) (lf 3227975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (lf 981897982156300482) (lf 7584161833)) (node (node (lf 106113677910173) (lf 3252619) (lf 106113677910173) (lf 106113677910173)) (lf 94905178124558541550665754) (lf 8855378520966094717072) (lf 132507192090799))) (node (node (node (lf 630829) (lf 141304157569248) (lf 630829) (lf 630829)) (node (lf 128104447402149) (lf 14227767303) (lf 128104447402149) (lf 128104447402149)) (lf 35738356260913) (lf 121510733455565)) (node (node (lf 117108525670547) (lf 3424553) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 10201579544) (lf 4228243495) (lf 4228243495)) (lf 8412670172896167501956) (lf 6913024035)) (node (node (lf 1946378261) (lf 3227993) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524820) (lf 125357748158536) (lf 103366442524820) (lf 103366442524820)) (lf 15906480331) (lf 130857723322538)) (node (node (lf 6644080675) (lf 3506557) (lf 6644080675) (lf 6644080675)) (lf 35738222026781) (lf 6241820693) (lf 141303419363561)))) (node (node (node (node (lf 548899) (lf 1007699) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 12080685108) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 598041)) (node (node (lf 1433745) (lf 3293449) (lf 1433745) (lf 1433745)) (node (lf 1342104577880981547) (lf 11274616849) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 106115288670369) (lf 69825498701915)) (node (node (lf 1253401) (lf 3424567) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (lf 7047028745) (lf 127558718357668)) (node (node (lf 1302559) (lf 3342691) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 14630764634) (lf 35737953558569) (lf 35737953558569)) (lf 14966989007) (lf 130307900350669))) (node (node (node (lf 565253) (lf 68726792364093) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 15301910628) (lf 30239321546787) (lf 30239321546787)) (lf 9298010295745849426076) (lf 122610245001371)) (node (node (lf 1450129) (lf 3178773) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 15033171985) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 6510338141)) (node (node (lf 6789122479188201341064) (lf 3408193) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7084346957107568115856) (lf 1916982) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50033081278531) (lf 57731273498665)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (node (lf 106115288703129) (lf 16108044400) (lf 106115288703129) (lf 106115288703129)) (lf 101553310987325458780586000) (lf 9298240007367613317292))) (node (node (node (lf 79790579942186610048679940) (lf 69827243663455) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 11274616839) (lf 1384489) (lf 1384489)) (lf 69823216672815) (lf 53332555767837)) (node (node (lf 1220629) (lf 3293473) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 10200989720) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 123709890896033)) (node (node (lf 120407060603027) (lf 3195211) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 116561118134336) (lf 33538661834789) (lf 33538661834789)) (lf 5167996997) (lf 132506789388457)) (node (node (lf 123708011454623) (lf 3449251) (lf 123708011454623) (lf 123708011454623)) (lf 105016045559979) (lf 5704933443) (lf 131407344681134))) (node (node (node (lf 1679505) (lf 3162371) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 15033171975) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238511067168) (lf 139103053766813)) (node (node (lf 117110136316053) (lf 3195179) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 105564391079976) (lf 11879702695) (lf 11879702695)) (lf 56630151012419) (lf 57731139264549)) (node (node (lf 4093911069) (lf 3440987) (lf 4093911069) (lf 4093911069)) (node (lf 31339772796967) (lf 138551887888456) (lf 31339772796967) (lf 31339772796967)) (lf 14832738501) (lf 130857655943338)) (node (node (lf 6644129827) (lf 3408255) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 14765695172) (lf 141303419347177)))) (node (node (node (node (lf 1597573) (lf 679987) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 12483338298) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 52233044189259)) (node (node (lf 1695879) (lf 3260685) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 442385) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 69825364451359)) (node (node (lf 1677910025) (lf 3391803) (lf 1677910025) (lf 1677910025)) (node (lf 91882494649641645491191824) (lf 15704948788) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107132035271) (lf 57731273482279)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (node (lf 3825655833) (lf 131956428636256) (lf 3825655833) (lf 3825655833)) (lf 16040714443) (lf 139104396091621))) (node (node (node (lf 1613957) (lf 14020088513050138345532) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 1917061) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244511) (lf 120960977551514)) (node (node (lf 1812111379) (lf 3293461) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 835601) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 6510338081)) (node (node (lf 828750302635278472) (lf 3391811) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3691421747) (lf 105565599039546) (lf 3691421747) (lf 3691421747)) (lf 129206509478091) (lf 7047274569)) (node (node (lf 14966841503) (lf 3408241) (lf 14966841503) (lf 14966841503)) (node (lf 105565532881048) (lf 16107159664) (lf 105565532881048) (lf 105565532881048)) (lf 123709085573321) (lf 62129856897071))) (node (node (node (lf 7379382255801213173892) (lf 1720444884832075838) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 442375) (lf 57727649128487) (lf 57727649128487)) (lf 106115691405487) (lf 68725718556701)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 1153045214564941984)) (node (node (lf 120409073901723) (lf 3244369) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661720085) (lf 12885737536) (lf 33538661720085) (lf 33538661720085)) (lf 6241787981) (lf 131957033566376)) (node (node (lf 123708011454617) (lf 3187075) (lf 123708011454617) (lf 123708011454617)) (lf 104466222637226) (lf 12470404363979179180050) (lf 13577312605488510992432))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 835591) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744829) (lf 139103322218701)) (node (node (lf 7822230220957683957892) (lf 3178801) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 123156577386536) (lf 12819226795) (lf 12819226795)) (lf 13490512067) (lf 59930162274341)) (node (node (lf 6241624093) (lf 3277149) (lf 6241624093) (lf 6241624093)) (node (lf 30239992635415) (lf 125358553464916) (lf 30239992635415) (lf 30239992635415)) (lf 1695823) (lf 62129722662957)) (node (node (lf 11476983971) (lf 3539327) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 120960574849172) (lf 141303419347121)))) (node (node (node (node (lf 1335443) (lf 8523849851) (lf 1335443) (lf 1335443)) (node (lf 125906229469349) (lf 13422862408) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472877) (lf 104576584825608357357961290)) (node (node (lf 927837191354318982) (lf 3211535) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 12885426193) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 123710025195727)) (node (node (lf 3825410069) (lf 3195197) (lf 3825410069) (lf 3825410069)) (node (lf 132503030849709) (lf 12482723894) (lf 132503030849709) (lf 132503030849709)) (lf 128106595131529) (lf 61029808136231)) (node (node (lf 4228112407) (lf 3424615) (lf 4228112407) (lf 4228112407)) (node (lf 31339638497305) (lf 15705342052) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 139104396091565))) (node (node (node (lf 319495) (lf 141304224522429) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 16912523388) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956087) (lf 53332555817037)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 16107044881) (lf 7315365933) (lf 7315365933)) (lf 55530505150531) (lf 12986944728738600452128)) (node (node (lf 50031738740763) (lf 3293509) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959873587) (lf 123157785346106) (lf 3959873587) (lf 3959873587)) (lf 120410416439491) (lf 62129454227497)) (node (node (lf 53330676293661) (lf 3359091) (lf 53330676293661) (lf 53330676293661)) (lf 34638710399003) (lf 132505178579145) (lf 69826438291503))) (node (node (node (lf 630801) (lf 141304224686305) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 12885426183) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 864796144299262110) (lf 123709890978005)) (node (node (lf 86321931657363) (lf 3227943) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 10201382936) (lf 7449485359) (lf 7449485359)) (lf 7822338331541218279556) (lf 6913040483)) (node (node (lf 981886983952629915) (lf 3375445) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464594523139899412) (lf 12885934144) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315628109) (lf 131407546245291)) (node (node (lf 1335331) (lf 3391869) (lf 1335331) (lf 1335331)) (lf 104466155389082) (lf 51132995625029) (lf 132507192107241))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 16107044871) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691323553) (lf 9298167940976811344076)) (node (node (lf 30238650327059) (lf 3162419) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 13134568224772871192612)) (node (node (lf 14832345243) (lf 3277151) (lf 14832345243) (lf 14832345243)) (node (lf 11437233557518980268054) (lf 138552693194836) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5302214727) (lf 68726792429613)) (node (node (lf 55528088969251) (lf 1187845) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 1826967) (lf 132506789224625))))) (node (node (node (node (node (lf 286727) (lf 9445818464106941382832) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 11274616837) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187757) (lf 696345)) (node (node (lf 647215) (lf 3178761) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 1106046) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557105825) (lf 9298167940976408625308)) (node (node (lf 10671562903) (lf 3522869) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 105565196386356) (lf 62126769446959) (lf 62126769446959)) (lf 4899528713) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3195235) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 15705260122) (lf 31339772813353) (lf 31339772813353)) (lf 7449862223) (lf 132507057873101))) (node (node (node (lf 73733) (lf 8255135803) (lf 73733) (lf 73733)) (node (lf 8412526040113556504708) (lf 15033171973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697964) (lf 122610379350219)) (node (node (lf 663569) (lf 3391763) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 14228267092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 14967070879)) (node (node (lf 101715631349911) (lf 3309887) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030833321) (lf 15033172022) (lf 132503030833321) (lf 132503030833321)) (lf 1044949476249747592) (lf 1908841)) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (node (lf 4362543129) (lf 16107044966) (lf 4362543129) (lf 4362543129)) (lf 62127843418185) (lf 8855504637150434525356))) (node (node (node (lf 1630343) (lf 1153060608667254972) (lf 1630343) (lf 1630343)) (node (lf 92370185240710) (lf 1187975) (lf 92370185240710) (lf 92370185240710)) (lf 69823216705591) (lf 68725718605901)) (node (node (lf 10403094675) (lf 3211553) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 1187966) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (node (lf 92484965266054652776169490) (lf 138550948364346) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1053955576194228418) (lf 62129453998121)) (node (node (lf 123705863954589) (lf 3375481) (lf 123705863954589) (lf 123705863954589)) (lf 94905178124558541550600218) (lf 8855446076609906966672) (lf 131957436268750))) (node (node (node (lf 9887797121271134814212) (lf 141304157569216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335497) (lf 14228185172) (lf 101716168335497) (lf 101716168335497)) (lf 35738221944865) (lf 139103053766869)) (node (node (lf 117110136283283) (lf 3457321) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 1630279) (lf 13060754226330580041762)) (node (node (lf 4093878299) (lf 3277145) (lf 4093878299) (lf 4093878299)) (node (lf 101167217803412) (lf 13422608456) (lf 101167217803412) (lf 101167217803412)) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 2886000675) (lf 3539325) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 51132995510293) (lf 132507192074449)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 442373) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 1549291054011318296)) (node (node (lf 1695889) (lf 3178765) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 11275477032) (lf 96218878664867) (lf 96218878664867)) (lf 141300197695665) (lf 69825498701903)) (node (node (lf 18143619768341) (lf 3473719) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 123157382692916) (lf 62126769446953) (lf 62126769446953)) (lf 99135754491495030974873608) (lf 129757741613220)) (node (node (lf 2214846491) (lf 3375461) (lf 2214846491) (lf 2214846491)) (node (lf 4362543159) (lf 125359358771296) (lf 4362543159) (lf 4362543159)) (lf 16040730831) (lf 130307900350637))) (node (node (node (lf 1122437) (lf 1711436586065690716) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 835589) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 122060556427466)) (node (node (lf 1712273) (lf 3195157) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 15033573472) (lf 4094009387) (lf 4094009387)) (lf 97322144410151951708749891) (lf 53332690051153)) (node (node (lf 720660063086346376) (lf 3440961) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855234388183685070992) (lf 16107044918) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1486230763086635074) (lf 7584161895)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (node (lf 101716973658265) (lf 16913350780) (lf 101716973658265) (lf 101716973658265)) (lf 101553901283135817486237712) (lf 1957999))) (node (node (node (lf 79791760533807327459983364) (lf 69827243532351) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 11275395112) (lf 26940786663461) (lf 26940786663461)) (lf 69823216672799) (lf 68725987057741)) (node (node (lf 29138736029715) (lf 3359011) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 141302345474209)) (node (node (lf 120409073885339) (lf 3342667) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 119859653066816) (lf 33538661834773) (lf 33538661834773)) (lf 6241755211) (lf 128108474212521)) (node (node (lf 106113677893785) (lf 3473785) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559963) (lf 5704933395) (lf 1974385))) (node (node (node (lf 1286277) (lf 3187075) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 15033491552) (lf 128104984289445) (lf 128104984289445)) (lf 11806208974138999439392) (lf 123709890928845)) (node (node (lf 117110136348821) (lf 3244331) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 109962437656616) (lf 12819243183) (lf 12819243183)) (lf 12027628456416746422278) (lf 59930162520101)) (node (node (lf 6241394717) (lf 3490139) (lf 6241394717) (lf 6241394717)) (node (lf 34638441930791) (lf 13422805064) (lf 34638441930791) (lf 34638441930791)) (lf 15906480325) (lf 1941613)) (node (node (lf 87650737709102135901454371) (lf 3441023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 120960574849172) (lf 132507057856721)))) (node (node (node (node (lf 1204359) (lf 1666398938913718322) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 12885426181) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 52233044189211)) (node (node (lf 1433759) (lf 3293453) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 1187894) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 12913153249393756454942)) (node (node (lf 3825410071) (lf 3440955) (lf 3825410071) (lf 3825410071)) (node (lf 91882494649641645356941328) (lf 131953475846196) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 114912455614601) (lf 61029942616103)) (node (node (lf 2080595991) (lf 3539301) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 138553498501216) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 132507057823949))) (node (node (node (lf 1105927) (lf 1711436585126035516) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 16107044869) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956091) (lf 122060489179290)) (node (node (lf 3422724115) (lf 3211543) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 1187942) (lf 7315267629) (lf 7315267629)) (lf 111063963566275) (lf 53332689952801)) (node (node (lf 828750302635262088) (lf 3178821) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3959857203) (lf 109963645616186) (lf 3959857203) (lf 3959857203)) (lf 120410282221763) (lf 7047274537)) (node (node (lf 8191210140627843104918) (lf 3441009) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101716906541208) (lf 16912466044) (lf 101716906541208) (lf 101716906541208)) (lf 132505178595529) (lf 69826572574799))) (node (node (node (lf 7379454313395251101828) (lf 1720444884831944766) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727649128485) (lf 1105974) (lf 57727649128485) (lf 57727649128485)) (lf 106115691405471) (lf 105180088500219139439820828)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 119856968712216) (lf 3288719403) (lf 3288719403)) (lf 125907840344261) (lf 9445746397716005126304)) (node (node (lf 120409073868947) (lf 3342673) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782372) (lf 15705047104) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315529805) (lf 128108407095464)) (node (node (lf 7084274890716363292816) (lf 3219847) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637210) (lf 1744981) (lf 13577312605488510795824))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 1106022) (lf 128105521225897) (lf 128105521225897)) (lf 106115691389105) (lf 139103322218653)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 125355600674856) (lf 16040452267) (lf 16040452267)) (lf 13893181639) (lf 13134568226422340206660)) (node (node (lf 10805813403) (lf 3342685) (lf 10805813403) (lf 10805813403)) (node (lf 34638307581975) (lf 14227914836) (lf 34638307581975) (lf 34638307581975)) (lf 5436465223) (lf 68727060930637)) (node (node (lf 93469629776035) (lf 1105925) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 120960574849172) (lf 132507057660081)))) (node (node (node (node (lf 1597587) (lf 8389615707) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 14227767301) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 104576584825608357357961242)) (node (node (lf 1187857) (lf 3244303) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 12886089792) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 123710025195679)) (node (node (lf 88520954929301) (lf 3277117) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 12885426230) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249747652) (lf 13208364209916567371846)) (node (node (lf 6375596055) (lf 3457383) (lf 6375596055) (lf 6375596055)) (node (lf 3825639465) (lf 131956697071716) (lf 3825639465) (lf 3825639465)) (lf 1712209) (lf 139104127590605))) (node (node (node (lf 581639) (lf 139104127525053) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 1032197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956079) (lf 68725987057755)) (node (node (lf 3422773267) (lf 3195163) (lf 3422773267) (lf 3422773267)) (node (lf 11879686315) (lf 16107315312) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 123710025212113)) (node (node (lf 50031738707987) (lf 3342661) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405347) (lf 125356808634426) (lf 3691405347) (lf 3691405347)) (lf 129206509461699) (lf 7047258185)) (node (node (lf 53330676293657) (lf 3391859) (lf 53330676293657) (lf 53330676293657)) (lf 67624193466427) (lf 132506252353741) (lf 13503521126143398363182))) (node (node (node (lf 368645) (lf 141304224686273) (lf 368645) (lf 368645)) (node (lf 89464347826477860678582280) (lf 12886007872) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105565935485086) (lf 123709890977997)) (node (node (lf 99516071190675) (lf 3309863) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 15704719384) (lf 3154468903) (lf 3154468903)) (lf 8412634141899923931268) (lf 6778806339)) (node (node (lf 981886983818403986) (lf 3391829) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608667668) (lf 116561655005256) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027432139) (lf 130307900137643)) (node (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (lf 1548349) (lf 51132995624981) (lf 141303419363565))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 16107233392) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744817) (lf 8265136760400524181660)) (node (node (lf 10256524826167014998022) (lf 3375413) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 138549740404776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120453701) (lf 13134568226422339960868)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835849238) (lf 14228111444) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989323) (lf 13429734148748914294828)) (node (node (lf 55528894275619) (lf 1089553) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 1630359) (lf 9445818464107210014928))))) (node (node (node (node (node (lf 286739) (lf 9445818463007429755056) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 11275378728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187741) (lf 794697)) (node (node (lf 9961593105864873607174) (lf 3211529) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 1826911)) (node (node (lf 10671546515) (lf 3359031) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 109963242962996) (lf 35737416605737) (lf 35737416605737)) (lf 5436416069) (lf 129757943210180)) (node (node (lf 14832607389) (lf 3260771) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 131956025983066) (lf 31339772813337) (lf 31339772813337)) (lf 14027448523) (lf 132507057873069))) (node (node (node (lf 172037) (lf 13946306041455445753914) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 15033475168) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697948) (lf 122610379350171)) (node (node (lf 1187977) (lf 3490067) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 1008928926708908190)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 15301640246) (lf 132504104607917) (lf 132504104607917)) (lf 1044949476249731208) (lf 62129454243941)) (node (node (lf 14966595743) (lf 3342701) (lf 14966595743) (lf 14966595743)) (node (lf 3825541145) (lf 16912449638) (lf 3825541145) (lf 3825541145)) (lf 62128917192781) (lf 9298240007368015970476))) (node (node (node (lf 1122313) (lf 139104060407996) (lf 1122313) (lf 1122313)) (node (lf 95668787273862) (lf 10200743943) (lf 95668787273862) (lf 95668787273862)) (lf 69823216705583) (lf 68725718605853)) (node (node (lf 10403111059) (lf 3244321) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 141302345490593)) (node (node (lf 120407194837147) (lf 3457353) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 12483280954) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 7047028777)) (node (node (lf 106113677910169) (lf 3408249) (lf 106113677910169) (lf 106113677910169)) (lf 94905178115550791936065562) (lf 8855446076609772716176) (lf 131957436268718))) (node (node (node (lf 1286289) (lf 141304157438144) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 14630469639) (lf 128105521160359) (lf 128105521160359)) (lf 11806208975238779568176) (lf 121510733455517)) (node (node (lf 99516339658901) (lf 3522857) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 11274731560) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 1876069)) (node (node (lf 6241361947) (lf 3359067) (lf 6241361947) (lf 6241361947)) (node (lf 103366241058964) (lf 15705112648) (lf 103366241058964) (lf 103366241058964)) (lf 14832771277) (lf 1071986469458493610)) (node (node (lf 3422871587) (lf 3359103) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 12544200348022960848916) (lf 132507192074417)))) (node (node (node (node (lf 1204357) (lf 811091) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 1089590) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 1794139)) (node (node (lf 1302663) (lf 3195149) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 12080021521) (lf 102816082665643) (lf 102816082665643)) (lf 141300197630113) (lf 69825498701855)) (node (node (lf 1677910037) (lf 3522871) (lf 1677910037) (lf 1677910037)) (node (lf 91880723694654925561987088) (lf 125356405981236) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 3391845) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 15033221216) (lf 31339772715033) (lf 31339772715033)) (lf 13893198023) (lf 139104127639757))) (node (node (node (lf 1220741) (lf 1711436586065690684) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 1089638) (lf 30239724216359) (lf 30239724216359)) (lf 1564735) (lf 122060556427418)) (node (node (lf 1204243) (lf 3227925) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 15301640209) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 53332690051105)) (node (node (lf 828750302635278484) (lf 3522881) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8855301943827497320592) (lf 16912449590) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813212455107) (lf 62129454243913)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 1917054) (lf 106115288604825) (lf 106115288604825)) (lf 114912858317001) (lf 69826572574823))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241189) (lf 12080021511) (lf 57727112241189) (lf 57727112241189)) (lf 96111964126363120197550110) (lf 68725987057693)) (node (node (lf 46732801122323) (lf 3178789) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 105563317338136) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 1153045214564942032)) (node (node (lf 102815008776339) (lf 3178833) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 123158187999296) (lf 29140480991253) (lf 29140480991253)) (lf 7315497035) (lf 132506789159081)) (node (node (lf 123705863938201) (lf 3506553) (lf 123705863938201) (lf 123705863938201)) (lf 103916399583387) (lf 6107586627) (lf 62129856946225))) (node (node (node (lf 1417349) (lf 3195139) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 15301640199) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421881) (lf 139103322218709)) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 116559507521576) (lf 16040468655) (lf 16040468655)) (lf 12027736546106405347334) (lf 55531981545509)) (node (node (lf 4093878293) (lf 3178845) (lf 4093878293) (lf 4093878293)) (node (lf 34638307680295) (lf 119860995244116) (lf 34638307680295) (lf 34638307680295)) (lf 15906611405) (lf 68727060930661)) (node (node (lf 11208532131) (lf 3473791) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 14765695124) (lf 132507057856689)))) (node (node (node (node (lf 1335431) (lf 860217) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 12885991488) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 51133398278171)) (node (node (lf 1695903) (lf 3326221) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 12482723857) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 12913288357932668928030)) (node (node (lf 18143619751945) (lf 3522875) (lf 18143619751945) (lf 18143619751945)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (lf 128106595147913) (lf 61029808365607)) (node (node (lf 4228112411) (lf 3359079) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542169) (lf 15033417824) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 132507057823917))) (node (node (node (lf 73735) (lf 141304224653533) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 16107217008) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211759) (lf 1810525)) (node (node (lf 5570207763) (lf 3227927) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 1916945) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 6510321697)) (node (node (lf 1269787) (lf 3195205) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 116560715481146) (lf 3557187619) (lf 3557187619)) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 1318945) (lf 3457393) (lf 1318945) (lf 1318945)) (lf 105565532782744) (lf 132506252353743) (lf 69826572574767))) (node (node (node (lf 237585) (lf 1720444884026638398) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 12482723847) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105565935583406) (lf 105181121517887267174711324)) (node (node (lf 83417800140907063963435012) (lf 3162407) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 123155503644696) (lf 3288719399) (lf 3288719399)) (lf 125908377215173) (lf 1153045214564843680)) (node (node (lf 837756402579759250) (lf 3227987) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 131954281152576) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755205) (lf 131957033337000)) (node (node (lf 8264866511433774596240) (lf 3342715) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 5704933445) (lf 13577312605488242360368))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289417) (lf 1916935) (lf 128104984289417) (lf 128104984289417)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 30238247673875) (lf 3244337) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 11275124776) (lf 12819226791) (lf 12819226791)) (lf 13893165251) (lf 13134568226422340206628)) (node (node (lf 10537361557) (lf 3162463) (lf 10537361557) (lf 10537361557)) (node (lf 11437260579666835947558) (lf 15705210964) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6376005711) (lf 68727060930605)) (node (node (lf 1351717) (lf 1089543) (lf 1351717) (lf 1351717)) (lf 68723839311917) (lf 1827015) (lf 141303419314385)))) (node (node (node (node (lf 1597603) (lf 8389615675) (lf 1597603) (lf 1597603)) (node (lf 6641602578041397330052) (lf 14228168788) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 104576584825608357357895706)) (node (node (lf 139273) (lf 3260687) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 13422362641) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 15101321423)) (node (node (lf 84122774184073) (lf 3309885) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 13422362678) (lf 132503030849705) (lf 132503030849705)) (lf 936859236700815496) (lf 13208364209916567371814)) (node (node (lf 6375858207) (lf 3539303) (lf 6375858207) (lf 6375858207)) (node (lf 3825639449) (lf 138553766936676) (lf 3825639449) (lf 3825639449)) (lf 53331750412365) (lf 139104127590573))) (node (node (node (lf 1122439) (lf 140754468831452) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1089662) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823350956063) (lf 51133398294605)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 55530505183301) (lf 141302345490653)) (node (node (lf 10404224882845128286226) (lf 3162439) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405331) (lf 12483084346) (lf 3691405331) (lf 3691405331)) (lf 129207314800843) (lf 7047258153)) (node (node (lf 87045020344130017658339344) (lf 3424627) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 94902964506261946789871642) (lf 132506252353737) (lf 13503584177088541343790))) (node (node (node (lf 368669) (lf 141304224555201) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 13422362631) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 105015844126878) (lf 139103322218715)) (node (node (lf 117108257235091) (lf 3326247) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 131951596797976) (lf 4228243499) (lf 4228243499)) (lf 8412670170696942895236) (lf 6778806307)) (node (node (lf 1286173) (lf 3424597) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 119860189937736) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 131407411765419)) (node (node (lf 2885984291) (lf 3441021) (lf 2885984291) (lf 2885984291)) (lf 35738222026805) (lf 46734814781461) (lf 132507192107217))) (node (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (node (lf 8560081976655523119240) (lf 16912449543) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744801) (lf 9298167940976811344028)) (node (node (lf 10256632915856673923078) (lf 3391797) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1450033) (lf 11275321384) (lf 1450033) (lf 1450033)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579116744491030) (lf 123159932829786) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731147) (lf 13429788193594314162220)) (node (node (lf 29140078370853) (lf 1187973) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 14899789974) (lf 9445818464107210014896))))))
set_option maxRecDepth 524288 in
private def p2434476 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1824512811510c228d46748a0d145a0dd45e9872d0f5e2714441899713ce33463918851199f1394641c6870bfd21f651e8115022234446678cd11472283451e8609144a182c50c8605143a04540888a2d190620644e2888313ce214c3d78a350b7e21f2688c43b1419343e12d88e79102239a667c461147a1824512860b1432181450e8ccf1472219450685bf145a21f4641cce51412327c1fa8715190521f640c89c5138e2724441887b10fa279c4c7892d10a631b423587ad14520bfc51887491a1b1e044004d0b8f722142471c9cb11c53426346885698db00ac0148c6c9a0f135c3834d058f2a201a677c79919dd340e5eb89009a031ebc67fc6db0e3933f636d872099f71b6c3d787270e3d33e617b809a99ef139438e4cf58af22142679c9190801336e4ee88fe991b336c4284c81947a08a4304860b144a28645168233140a323c6468c80991f1eb43d78a350b7e1d3c1948804990323f44e28c8117a6323a640c029004e20641ac87250e5228246408a2899e327744c74cef8f3601da676c9e713da220c43e89c512160ddc1998ceb9032339450448e197e22382674ca2d0c1228944308a3518ff2f4c3d78c7e99cf1ebc4294ce58e4a1ca439a8a2917962812671c66d19c3134c2f54cdf920e27a44944cdd90fa272266dcc7d17a533664298cd78e2a206266ac8f31177274c45d4ccf947a1814304860b143a28946678a1899a727244e5892c99a327ec01186050c12182c50e8a25143219bc2f585ef09a6210c41f8183059e01da667c02b0052216c3378a350bd6135c514873917a227144e389c9110621ec43e89e7131e24b442986fd0f9e11aa666c1b308b9332e42a858510a533260438141113622f64ea88bc998f1dbc3938c489987330c47e4cc598fa2152661c88313ce2152660c329093132fe20783d4997b2734606871e9977136403b4cb987ca20c265bc87f11c932d640a88fd13d226ea659c6a30a7e18d2658c81b104228e4510865f195f1a643174cad899a17aa655c79f00ed32a63438850994f19dc41f4ca59062328e4e38ca193ba276a64fc029004e0ccc1ac837717e223f264ec68b10a9326e2df86d698d731ac4724c998652126a64bc3df078132562a086349927196c3174c9191022412647c3291469323644189e710a5322e20d8076991327ec4fa80230b7e218440286d70db2201c34f86a10f2a1e5c04d807705f6061c24b4c87938e277447f835892bb27744ae4c859842240a641cc4110a532061d4821b04f931fe4298c7d938a31ee4f489e698f31dbc5144c77989a271263ac7d718e727244e589b490ef21dc0a04c718c7a20c2637c4e90e3931b636d86f898d726e44e64c6990da23a414448db9386236a633c3c11223220c4884c65866a318e014802706b131863a48c5f89ae149a62ec7891081316e35086d698b322744a1c9c31285315e043889b10e223ac1444c2d985a23fa62ac5c9143923be20c849a90ef230443b88ef0511314e20c884098a326ac4774c4f866a0fac1aa4c4d93d2265a625c56b00ed312636d86f6988f1dd43bb8064988b03942f74c43882a01da618c5611861310619989e713da220c43e88fd1252242c1ab8469021a0de261fc70b0e1215b43cb80769877165c61d4c3d853e1daa61dc2fb013530e60a6815502a630e40108293053201dc298809a987305340a985350a7601dc147809a986f150414f8020986b158c1618076980f301c5c84c338ac618ca618c563107d30be4c78c2d93ba271a608c3770e3e2434606c9b91339302e0fb870c980f2e5c6088b951816303414e829f052e2ab45368a271042301c5bf85410a7e14e4010809b00ee05543358c289857032c1ac4c2987aa06cc3174c2782aa18ba612c45507a9308e4e686f5184321fc4c94c1f84660dda605cc0d053a0a5c5568a6d144e302c5cb881b10422e545bf8153029a026c5f480770ec219a42cc862c983715bc3b04c0b981a0a5c6058aad144e18cc5cb881b172a306c3358076983b21bc0064bf7801a08145fb4c1b8cd218ca60cc66900ed30366068b96982f104c5f44c0d981a2ab4513881b172a305c1ec8c0790362e542098c06982f1da45f4841307b130365568a27181a05e45cb881b180e2e545f48768982b1d8c3b582cf0ac601da609c4b70be130365568a27181605341e98c0d0ec62fa45ca8c1190362e5a607c2f703e930360d58aad14da289c17d809b0b262e5c3b4881b10422e545bf814d17d1302e5bf8c0990422e5a603caad144e206c4108b9516fe104429c8076980b226c601c065180321c44474bff90da033c5fec86b00192fee2a0876897f300345fbc06510d6274c4464bf586ee2fce4e28bf193d2241a5f7c7390ded2fae5f5889897db25245f5c9d3129d2fa63c8878f00ed2f9e20183d497cb11144294be38ede2f861fa882e89e313c429d84b497bf08dc11c8bdd801a021c43789d511352f6e44d808697b320b45ebc87d13bd2f56258876097a71cb440c4bd18e7220625e7c4d716c12f3607585f09797135c10d870a97932c443968b14977f2efc5de4bc187322c725dfcbbf1782086c5e3cb1d178b0e8c5734bc396ea1cb45bc4bc1977e0e441c6821b15d52efe1c08361177b2eec58e839916012eee1c4838d16092ee65dc8b990e5a2e725dcc7290e722e925dbc02f018a05dc0ab808900ed) (ReplayFast.packedGroup 6 0x200a707cdb506f126064c189809b2b00740aa8d949c1b03d41bc4e0b8ede1bd2704c1f70ded381e3b687089c0b2a2407583ab0269380e40f83eb1061380662f8aa09973207c65c4c5f815a029c62f4de78e9e2a326f2c23306f523be3a48ab50db62ac243dcde5152a379c5608ac511de1a1c31b8df110f537b63038aa090f7206c43d8abd17b22ac470088839106279c55a87af10a121ee40d80ad015637b43928819138a271c441887b13ce276c428882d0f5a1db44014ded903602b40558dec97b32f443b78bd89c03206c05680ab014e27144ec8819105a1c943b68807157a1d0462f8aa09b031b6c6c04dff989a27626fec8110e3d37ee4f38df993d226c26fbc7c90ec1379604680890d7e1a9c3138aad152a379c5608ac511de1a1c4338df11bca11e42418df7103218243038a8915420ebc6fa8a8c9bef206c4e2888313ce215422283d5153137d605680a70e4a1cfc29384d7156137963048607151237945504df3885e0f742484df18152029c1c0838907262a4454480eb026937be68e88309bdb201c402876d0f5a37ae4168d1d10a137a65ec88189bcf23bc04680890cca19bc3534de591de02b405480a7026604d42fc8de38bd2147a6f0c6091511377e24b8a9c9bbb0ccc1aa4ddb8eda21026cec4e51b39304e0658c129bb321043b686fc9baf0e3454a4dd5876203ac1db4dd38406312268dcd1b120d374625b851e9b9f080c37c4dcd815a02ac4028837100123be4778dcb9b8e2ab26e4c24d0fa5371e3008aa49b8b1db437a4dc389da31640434dc181a60d626dfc2330e3d36ee1bb8db593da36be4e5890a9b5727b46d2c9cb133523be56288ef152236d454e8a95071236ec4e2888313ce1a6455488210d7e36ac55286870c6e02ac0548daf107a369424b4dbd8f121d826ddcaa5158a23bc5488db5153a2a541c486051512180c5508819015a029c39285250bf22ad46a18735151936be2e486871b7627a46d74dbb9042259c4f3861b10a214a46dcc7ad1b6f1d8455c4db58d322aa44108aa50b921a1c31b83991b5e220c4f38db39a322a526d8c7af156923be34c8aa9154a1afc6d58637158a20842e48a9511de1a1c05580a91b5e220c4f38d1910aa2a742178419092d36be6d78dac91df02ac0548381071a23bc54e4daf938a256c05680a9014e206439286031542149429385f9096e04b406585e69b5b18145444dab80d6019c34286990d0536a639082331519369e0998a889b4b10bc42a4da387ba20c26d0c233061a09726cfc30d0fa536763d6871c9b370f744234d99985e1bda6cbc65f108536562a28634925f02ac05387250e7e0a145464881910224ba6c9c33b06f12f5e5eb89909b2310bc222849708122a626c7c7ad0e3d363631b85f29b170ddc12684669b1312fc37a4d8788620de26c2c4b70be5360e3b688469b0308cc3904d778b9617345fc4c1d87020df41bd843b066635da437c9d510dd21c643884bd1839301660280869aff0adc158846c9afb0ccc1bc4d7b837210e42354d7987be11a26bbca9107522a726bac2290e3d35ce1cc833507be0d526b8c88d00c92f665ec89c89adf130437a4d6d867221b25fec42f07a521b64368bfc9ad710bc1ee84969ad30fd44184d6781a60d5a6b2c0870f7a22844be89ac9ac7274c4a444278962157c2704425884e01c42124ca790ba35846458799194d358642188410cf233ba6afc81b1062276444189e717c934162de8d04991710746454d5d8ad215943834d579aae356e339879d107d355e6558d569ab3074433a86d29aaf20fc42086751915355661885429aa715bc03b86750f5135462b584da9a9f15ac2704d4b9a8e1e743cf8d4a9a9b351c3cd87991a97306403b8d49883a210a6a3c83f1082106c60c4d45834606bc24b4c198cd630626a1c3af1a83074c0994d3f88320d8a69ec69f0d9d34ee10a802090ff239443f8d39939a206269bc1d3193134d62688020991f241464788189a670ca42494d3190423462697c2410501251e4dc89469a5b19bc695c4d70be934a616580769a4f10ec4294d25908621041b1818517d1348e17882489a43192442a8d1f905a347663d89d89a3727a44c64d198876215268bc029004a08cc39b825a9a2b31344c64d119a2228b2689c6b308d5264e4c9885310fe27ba688cc6d1451343e043844f1247227c4d5892299eb086c3a587089237275448d4ced84361d2c675c7810e1133a62bb8cf499a30ea46604cb187523262647c88113a125de4e989769913100c1b048a387520ca42484879810e21e44514c8187d60f0a5e5c1550c6921f625784f886eb0ccc1ac4115821627ec01181150c0a182450e8a25147a32c4411881b1042284451c8a21146219940aa814d0bde03bc5f48371881e211a08ac11501ea1814304860b143a289450c8a3d10fa28546748c81141a28b41ba8371191e220c4cb89e7179628d439687af19a12f2e0148027004a322440c89c7139a21ec43f88ff131e23941ac8c6d04b628245148a050e922f2a644c5bf13f6008c39287350e522814514832909ae3224385880703a20864672c79500ed323e014802711fa27141ac8cea990333a451e8609144a182c50c8605143a04545068a2d1902323a64fc4191085323e64f8a0919ca00a40128ced10a6323c40c8a051a1e2742640c11506e63202674c0f5147a)) (q (ReplayFast.packedGroup 6 0x151268ac71d1a2a1bd26e7c02f030633ba6e5c02f006617ca6dcc33506a936a640d882c9b4f0c343ec4d358e4e1bd24afc9cb12bd34364e58990983b39044f7490b8db61cac6e748ef90361dbc6808dff1059228e6e58ac51582369c55e887b015a02a4033806b0c6e2a54451890b156a307440c8e0111dd307640d80ad015602a44e389c913ba272c4ed89ed105a20c43b683dd10061eb4429842f0876377a485c8a3152a21ec05680a900ce01ac6f888ef8dae1a12451ca9512162b14560881b1b4e2af4033806b0c6e2ad4477842f0876111454e8a9910c21a147008819138e27344ee89b913b62674416883107ba1db44468ab5152a02ac05480a7011601a44ff8a4507aa0f4c3148155183a2ac436d8ab90ec20a7c3d687e304921c7c1198a8d1146089413f4c1d811627fc522808d1b6e1f2c3f1829f1a6a1c1a485cda7157a019c0358df1071a1a144308a9c91df242c07a8ab5152a2b14560881b1b4e2af405680ab01160224033806b11de1a144308a9d08ba30744ef89d9139627a44e489e71032214c39287290f5a2ae466ccd0d1561307640d888d0c6e20b44188cb91ad21db41ee8a9915220f543148db910321ca439a8ab119ea2a32477cab5158a206c6d38abd111a21ec05680ab148a023431b8e011032271c4e689c913ba26e44e589db133a27b441688530eda1eb44008ab90ec215042ff84e509f21d3c4778da892172ad454a8ac51582206c6d38abd015a02ac033806b0c6e242c4308aad0d0a181c6f88e01154220644e389c9138a27744e589e913b627b4483882d10a60df43b687ad0466379c400490b952a2b14560881b111a022c0448637153a1174433838d0cb62a94301860515422a247218a99183a0f7441889df13b2272c4f4890b1392279c66c837c9c8732e419d89df1b5e0de260ec38d158a206c44680ad0152029c03389ff0c6e0f5431481551b72206439287290e6a14945588a8d0bfa3074079812c921f24c44874e41981a1c72700c7291c022ac26b7c6db0ede35ba71fc7ad0ec5369e55a8da7152938f61d784909b4f369c6e58ac11c621f3405680a7011601a44ff808d00d617f456287c90f5e38f440c8df107222a9454686031542147c292874d09c21eac5ea8ab89b4f372c5608e310f9a02a4053808b011a2ad43e48ac50f5e38f440c83810726369a71ec81b111a18dc4e389c913ba272c4ed89ed105a20c44298be515721db41ee842f15321d8431483d49b97223432f86651b9538ee1bc8e39901a214a719c10911cb031c1ea488d90f602b4054806700d62aa44728ab1111a19f434186d710b6217c55e8ac5153a1ce44108e2d1b62214c4f689cb1392375c40c4d918bd204b2446caa9111a19bc5568d91157a2b14410868b156a1ebc42889ed139627246f68bd29b232ad44728ab10e5222343378aad155238cc54a8ac51be2364271bcc7d10a138ce4728ab10e5222343378aad155221745628a9d0d162aa4717c8211c5a375c714ce3510a93646410868b103227244e589ed10aa346454e80ab01523642446cded1119388e4308dd71539223644688e5156237363948ab4911b21ec033806b0d0223945588ac10c6e02b405486d715522074520809d13f620645ec89c713922af44ee89cb10c2276c4f68a9d158a20b4418877b0ef20fe4032888d13a638b444c885310aa161434980870f762ad2472c8e5158936f665c8d3b99462062472cdbd00ce01ac340868315522b0440e887b015a02a436b80ab011627fc0468637156a38044728a911bda20644e389c913ba272c4ed89ed1ad220b44188a9d0eda0f744308abd0f921ebc4298ab9085e1d842488543003a12c425985f10bfe048407748e58c6e2ad47008ac1015a029c4ff8a45152a37c440c89c7139a27744dc89db11ca20b4418876d07ba373455084d70a3e17c438684f301ca34ea6e6cab510f6373471185e901d61c3454481f704362a34119804904b5388e2f8870306cd373655a89ff148a373438387090bfe13440fb821b042a2a3401082330206096c0248a889c031c943998e009b7310ec4e389c913ba272c4ed89ed105a214c3b68db89c3f10ec6be4ded9be22a5260ec0ab014e086c384828504fe1db4114882d152a277c6d78c1c9b9b29140468c5f10fa1c1a6dec87b015a02a47118dbd157a373470f87491bda2ab26dece29155218dc7178aa1158a20846de866f10be2a9454e85c91c6238b4719874d156a2a343d783a310a638d663e88189c6702b405480a70a4e12dc55a87af0c0a2a2442989ed1396257c4e485e717a6032c1c081349c631cb455a4dbd9c5e2a845628e231552019c0358637155a19f462f87251b7a2ad2717c607155a19bc3018aa49c5b10ec54a4e299c462aa443d80ad0152019c03586370dae2ab433e8e11157a38a462f8dec9c2302b40558e109c531c947148ab49c57181c5564e29815a02a436b8aad158a36f63d780ad014e2084345885113da27ac4e589dd133625a43038aa109ae147c272871d101e186c55c85291b79389e4dc89b69c4b142412f4e239c46022c04687c89c4721ec05680a900ce01ac3c98e1f155a19f43038aa11c431d246834e1f90b61b5a70eca8d075a2a4270dc43510a538663c48ab89c2f0f7c19a83569c2b1d24403489d913a021a4a4c065111a274c4a4852c9c271eb44014e118f26) (ReplayFast.packedGroup 6 0x376c40c8b79138e0ca43a789dd0926276c756c3dd0812101c2028b7b00ee206c2dd882f0eda201a6edcad316420e4c3d78819138e27344ee89b913b626dc7558b7b0812124c17f8ddb0fa53a9e74c83d49873265c3b28c3916fa35047528ad29d3f16b45f5cbeb010d35065908ad3072620644e689b9133a26dc4e389dd131e2dcc36d87af1ce208a46a082ff0fa61dbc5bd8e9190be3a8a6a0cb73154a09f40fb86f70ede2dec615c40910be30aa61ccb2115a60e4c40c89cd137226745b9874f16f22df43d78d0109ca30e2641c29f07a530e65be874f16f22b4c5908393103227244e589ed139a26e44db8a65154a287c61c8b7b0812217c61583d505fe0c7413b87d30fae1db42ce8b770a3e109c2ff81ad0ec2166404d4c399036320c4284c2b87aa3a64248499796e61d9427d8a1f009e04cc0e38c2b1d222dec753899716f930ae027813314ca123c2448c2b0e9e0a0c14281ef04920bc41e94c2b943e013c098813302fa122424781c71a822c842308a65154628745528b7916fa218c6158bd107122c245f380dd07a6056464481f1057e30640108077108e13cc26385690a3d30ae3d786db09f6092c4e389cd1d3e27744dc87710ee6263c4db899d1ce23404114823909ca09ec0fb86f9096e127c262851f127216744e187d711ee0c3a3b2cb21049629945518a1d14c62a9450f80f50eca1b9c3a68e8b16120ccc5be8c2b071220644e389cd139227144ee89b9139627a447f89b713da241c1bc837b089a112c114823718722b4c7568b7b1d5e0bfc759832916f13ace40d87af0fa61f5c3bb8ce9010e226c4ea8eb1911e2344623820901a20d62757c49304fa3a161ee81f706a930e63a68105009e040c1418281063a083c04d802109ea3a12615c74d16423a2c584833301ea30ac56983871032271c4e289dd13d223fc483837b045230e453288e5021206a41ea4c2b9d162c243a6804f0712206419989c7138a27744f488ff120e0dec11482830502123c0fb8c2b02693aa6265870698730f742438c389d17086c644476581ea2c845328aa516e61b6c5be87651d522b4c1c98819138e27344ee89b913b626dc7568b7b10363abc5bc83290e9e3a2c24981a307ba101c41781d70eda16fc4034eaf8f5e3aaa756c409092a23940d181089d57206c3b787d3105e0bfc1ee84929d531d945b98b7d09f6287c082804f1d222dec4cb8ea796f20ca43a78493050a0a0c201840503de0892748c04f14ca2a9450f84090926125418e8323039a026c03b84f50b5e147c2638d4f0ada21124cbc7af16422874531881b0ede3a7c7488bd116e20e240e98b09080612523b2cb730eca2b4c4cb8ea596f22184751c60916e13a2e3a78329164220644e289e9120e27244e589ed139a26e44ce89c713ba23fc4ed8e8b09221eb41ee84030e3e38ec584822906de30e61aa81f704f930de0d184891c65265e5be8b2115a60e4c40c89c513d2241c4e489cb13da27344dc899d138e27744de89db0db603d45328aa5143e1ebc7388e3b06de265c5bd881b0ede2f64417881510a218dc30883dd0bf62dbc1e983d5187218b24cbc85f16e210245328aa5143e23940848997035206c40d1885109221a2c1918b6f183218ba4cbc82116de299408486a5035230dc1eb476594ca287c0278103132e2de4194874f050a0a0c0f78021049213cc17882f90a46149421387f10eca2dda4cbc103009e04145908b7316fa13ec50e8a63154a287c2fd899716f6102442f83d307aa2dc461b8e910eda211c5bb817b052e30640ac4e918f5e24fc74f885310a22f441b686b11d2130de5328aa5143e20845bb8b6f052e306461b862c932f2df43d787cd0db62c845328a1d14c620a440d876f10c624fc74f81d310a62f441b68ce51ce20c74243899707a607cc1244ea1839a04d274fc6db138e27344ee89b9131e26dc4ce86f70fa61c7c0fb82ff045209ea49fc7af0db627b44f78e9d139626e449a8991133626dc4e986f51a021f4449f849f0aea13b274ec7af0db627b44f789cb137226444cd89b70dea34043e88551093e131274dc5bf03a23a1a74cc1a102ea075a74bc4d500ed35060278d409d2b013c6a149979332265c4ee89e9131e26c437b87d303ee0bfc13d4e9387ba20ba748ce710fa237e66fc89969d1f14f425a4e8d90c216fc4024e8b954a287c24c849110ba0f74203840516f620bc03b876d1d1316ec4004e878f46201a742c4cb0a453a0e0a483d49d031f4c73fc82f194226ca73ec4d50e0d39ee1ed83d302f23052672c38107122c2420184908f471e5c67247a18f4201d43d14e7987122c8273bc4ed11e639d64e9893e9ce71bdc37e86dd098939c636d87af0e3d39be4e5899b0e3d39b639d8d9e9cd70cec22283c29cd32f944298e67886a2c72732c07300e21e92731c66510861166317862d059e05e4618807688af116404a84569cc32bcc5c98b9716760c3421a84669cbf30b41aa4e5d8cf219dc03b4e5b8ce619d403b4e5980e601d42114e578e52206463b87209cab0d941b0818301e1394e5a083e516a93946019870a9c9f0e2c726c33b08620dda725c9dd0b9239264de88149c8f083c3844c118466304267cc04319f135866b08e45805e00cc2f84e43858e108a720c33506662c6a6f3c2031bce374a6ffc6db174522664e988989bcf32141aa4ddf8962))) (q (q (ReplayFast.packedGroup 6 0x3aac41788951d6e2dd2772ce9716f9226644c80869dc70b0c1514ee184d23b7e3038b5c93cf09dc1348b5d080612543038b7103a6279a13bc26916ba09dc719cb7910c238ca759c71b06ed35063278d2387fa20c2672c2e705ca0dda61bc44d18031a3c42a427784d22d7413b8beb875e279e3058ad281a303441fe835691cb0ff441885a582e20d5a13bc26916ba16945be82771642092c5518a1d14c6287c40d8e9716ea239417f848f090e0f544de87d30eda1dbc5b98e8b0e122c24761826b1d6604d456949bd936a26c44e589e9133627244f3881910a60e241b68b091ce23a2c5b948e584ee2df474b881b1642092c5f583dd080612245848ce5066620644e489c7139627744ef89ed11fe26f441788e510a12fae5ba87cd1052218c5be827704d229945528a1f09220f4c0e98053050a0a0c6a0820f1a452396343876f16e61db45518a1d154a287c1ee8407080a20c444a835500ee18dc0f181f7102a1c3c308855f0c5a2dba13bc26916ba09dc2d2cb7b10be38ca13bc7cd1052218c5be881b164209a45ae8461049629945518a1d154a2dd43a887af0dce3a2c5848333071220644e389cd139227744dc89cb13b623fc4db899d13da3adc429885108961a1c2d2876d16ee22541ee8beb05fe123c13b88e4912b1ddc418835506ae08240b888d5112a311a5f5c49107a6074c0e5829d186e026c2ff85970b1e1d822d2c82f0fa22fac1fe83fb0b4a3002756c065112b25f444a4ea599ba2062472c81b0f9a2c84134824b154628745318a1f16ea1d443738e8b16120e24759881915a627344e489b91396350c09a89b713da23943eb885101e616743438ea3830a1b4273fcb5d1c67181c5b84e078c7a2dba6edc7ff0ad2201262cce8b16112fae3e9882f07f60c3a3b2ce7f0fa109a65ba876507020ebc5f58b7d04d22de4194874f154a20644e389dd13b63ab41e98e910b7e3a34403875b16ed09a6751824b164213ec3b28381075e0ea45848beb16fa0ccc5528819138e27344e489dd1372272c4c789db11fe26dc4ce89ed1d4a31645b9874d04d2125c6ed8e9084d30bfc1348e069bb729945528a1f039607446ab8b7b103621443438e331bb5316636d8d011ce23b2411c86f5093e316276dc4a70e393ab65528a1f1d593ac60e884969d5f206c4174ea78db62dca752c3dd08122dec40d882f0ede2dcc3a68eae9277127c49d4ea38eca0ebc5698b7d16ea1eb43d78b7906521d3c7468ea290df21bc0064e919d4e125a62cc461154628747648c490dea081449dc7d30fa20c3c2a888f9098a25f449d4beb98b22dcc3a6876507022c841d48b09090612341d78ad309f611841258edb16ea3a447528b7d103227344dc899d1d6e27244e589ed136e271c4ee88ff13b60ccc5518a1d14c62dec40d8eb310a60b645f587771d620c3c4ea88f497d72df45bd881b0f9a1f445f5882c9d631ddc7584edb96ea2df43d78b791db31eb45328aa5143e2ddc3c08763052e200414e85bb0b6a01dc04d8ed3828a0f5262cc76507022c841d48b09103227244e589ed139a26e44ce8333075e2b4c27d8aa314c62dd45be86db1db21c7c11c8ed316f221744308b7b16e2206c428868f0d1a021c62c8eda9da720644e489cb13da27344dc89b71da53b665be8b750eca0e0459083a9161220644e389dd137a276c4c78483091a0ccc3d78b790e9e21744308b7b1db22dc276ec30f1803019460088f49db727344dc899d138e27744de86db0e3a205425384ec9db31eb440d84fb14ca2a8c50e8a63154a287c36d87b90f7620545bb8ed90eda1de43bd88010b7616d41e9829d052e026c03b818b02be301276cc82f105a1bd41fe83fb0c9a128c76bc065098a224476ac9c312713b4e7488ed29cef39c411c8e771a013b4e5be87cd16f61dbc40d87d117b22fae2a98bea9da30b6416b83769cef1b6c62486f50fa61f44102849f061e168c73b4ecf87ba0f4a766c3dd01960d5a765c4931d0a0a1249bc9d5126d3b263b6876f16f63b1e20488409d8b102472d88449c0f381c3e94ec3818a05dc0794ec18c6e211a75fc1f307a53af602781329d77207431e882c9d73013c5694e978f5e2dd2615c3dd13ba276c4174997857e0f4a3b2cb751642092c5518a1d14c62a9450f8765132e1b9c3a68e8b16120ccc1c48c2b16fa20644e389cd13ba26e44ed88ff136e3abc249849505fe0ca41918b790f5e1f4c3eb876d0b3a3a5c5698eb310822dea759c389103227344dc899d0f5e3adc4e489cb13da26dc4e389dd11fe0ccc40d8853089a112c7594eb7846e1b8c38f4e978e9a013c0e68e970a4d3abe5528a1f07ba1024203840506aa2dec03b81f7103613544178c398eda1c3a615c74d16423a2c5848389066613ec40c89c7139a27244ee89b9139623fc4db89ed18722b4c61582ff06522de45be87af0fa61f5c2aa8e9117d72df45518a6316f6218c40d86a910a2214c67485ab033e112c5f54c2b8e9a3a2c5848b2106660e2440c89c713ba23fc61c8ad31392272c4f689db1d4a2a946158b7d0f5e1f345528a1f16f6218c40d88510d0e3abc1ee84070912101441880770c6e3ad62dc86d09d5f12440e58ddb94ca2a941e985ff09ea026c14e8b7692471ec43d980871246114261cc04f026204cc065848f06b207dc142499796422a9450f8b73132e2b4c61c839316fa) (ReplayFast.packedGroup 6 0x1b6c37086e3001a082443589d3119d241e408833d040e1bda197c2bd065d0e5e0de839708d1225603a842c84d309a444a83af15a611dc23c890714ca2a942298455013618245b885b71d9122565ba8269120e2994552845308aa026c49d8895127124ee134890714ca2a9422984550136218449cce3316e1241e1348b2116fa2994552845308aa026c217893912760e041d7846f15a624fc5bd88410eda2de42b98aa3143a298c5ba8bc31d0e1ebc5e98b73138e27344e489c50db627744dc89cb13d2263c4ce89ed120e1bd46808e7110ae38ec24f8c58927f24ec13483af15a611bc1c08a65154a114c22a809b085e2df440d8b79143a298c5ba8bc31d0e1ebc3058b7310a61dbc49f493b92722c845be8aa5143e24ec5bd84091a4a210c4208b090712266a4dbc79116ed266e3b68b7916ea2f0c3d78bd319ba276a49dc93916f22dd45e189bd12762dc24a9c53f0c5924e64a98b7110be2dec134847316f22dd44cd8b7312721dbc748495384d21aa4431847316f22c845be8a65154a114c22a809b085e11841258aa314c62dd45e1899b0f5e2dcc303895316120e245e989c7139a27244ee89b91396263c4db899d13da39dc429876d10423b845bb8b6f052e264629f876892a72994552826908a6115404d8b5d09ea1b6c5be87af08f211cc23e8b21085e28745318a1f19120d8c0fb82171dc2214c4f6893f13961db44c88953108e1be41398185096e01dc772c5af0a3d3b865528a1f10422ddc5b7853f18323b7e351862c9d97074c36c4d2588123a2c692884110863224732856f042e01da6fdcdfb10a53b2634f86d698b3067407b8bde912b3b2c5328aa504d2114c22a809b0b6e0ca45be842f1d92225476f88191392272c4f6885310362dec2048c589dbf2a9450f87250e5238243d18b729d972c8473c839316122b4c20181d3196122565528a1f0f5a22544014ec9880e3ae60e8849a9d571e0c4204e9d839a126a719c6a91c653a6e2cc858b100938263ff858d100d26f65e18b7504d22df45bc87af085e26f45bd840913362dcc36d8c5913da272c4c889c917a639e45848ec91c12322262cc8531042365c5b749bd84d22df43d78b21085e206c42989bd13da272c4e48bd31cf20e4c62c8b0915a62dcc20181d30ede126c17f87d293b72a9450f89b50fa60bfc5bb849b03022fa24cdc26916fa2994552845308aa026c590842f18b23a1a49dc26916fa1ebc590842f08c2092c5518a1d1036214c4de89ed13d6272c4ee8991133627244ed8bd3127631645b94e918db61c9c1348b7d0f5e10bc40d885313da27bc4e589b91322266c4db86f51a0213f627e87d09d0f2dd45528a1f16f22f0c3d788191392272c4f68853103620845bb8b7b16de1e2429f8769108e0a5c60c4e339dbe2dc43a785b50c1213d45698beb809e14924a9c729133627247388bd304520e4c75c8282927309a45be8b790f5e1b6c394847916422994552845308aa026c2b9842f15462874414881b0ede218c42989bd0fa23a7435489ed13d624e44e589dd138626444ed89530dea20b42ab85aa9277206c3d787271ce21b6c3b78c491a0208e43e886f5105e0adc2d4893a84d309a475549e78d0e1b42482c04f026909a61348725154a287c5ba890513ce101c202807717861ca419485bb1d0e2dca4f3c90516ea09a43928aa5143e2f0c394832916e6125c74d8493075e3a42482cb2116ea2fac4f382690e4a2a9450f8bc30e52217443087dd16e62df45bd8b7118b2206c71983dd0806101c2028b0900ee0ccc26a870f03ee0d54482893113ca27cc41886ab10a138ce5ba82690e522dcc5f58bc30fba1c945328aa5143e1c1c3848e3309aa086403b4eab96ba2dd4399826897d73b2c5f58eab04d12fae5f58ecb86522f0c1344e838eba18ca719c7070e12132c1078e8300412fae1348beb16ba1d047194c5987020e2462c4beb84d22a9450f8beb080e101476580769db30d54480c9cb12013b2e3928aa5143e2dd45e187290b762dcc3d188009d8b08643844beb84d22f0c4308b7117d609a45ba872916e612445e1872514ca2a9450f8b770f020f4c3b08801053a0a5c2c385bb0136070c03b49e784d2279c1948bc293cf09a44f387ad1d571c945ba8bc30e521ffc5bb878116e5279e1348725154a287c7728b79065221845b889e7080e101403b8edf0f5a2a9450f85bb112a20024f3c26913ce1ccc5ba49e793ce2d72623c28f05f9279e4f38b7497d70ebc3048ad293cf3b945bc832904d21c943948ed916e523fe3c587610abe1c1a472c1ad07a9226e2de86d4912b2ddc13bc7850f0e01da134c26916ba2fac13b488f97d221022d0c29707a509de5be8277164209a45328aa5143e3b845b885a116f20ca4249849907ba100c2048407080a074c5848b7b00ee014c1998389103620642de89c7139a27744dc89db11fe267441783551d961db40fb874b100609ec5b98b750f5a08a4376871e8b433b845b88b7d04ee2c841348b5d154628745318aa5143e279c58483891032271c4e689c913ba26e44e589db11fe26dc4f68ee5112a0bfc19187d70fa616843b6888f1d8a2dea447c3890666206c429844b089a021c44d89d5111e239462348959dca2c845be89e716120e2440c89cd137226744db89c713ba23fc4ed833304ee092c5518a1d09260f742048b7b1036)) (q (ReplayFast.packedGroup 6 0x3c8279fca2f156a2d4c7908ba29e7b135c5b64f3b81d217d279cca2b1e6f2ac47908b9a9e6b11242238c049e672d34798cf2117093cbe19d8f129e5b29247924f2b827a2fe2794c855086a2bac7908af89e4f22bc4484f25947e2b145d78f2116b53c8e5a78b911e433c5c33c86771e3f2fa464588409e3b2aa400c8015002e25f24ffc30d13fd3c6e19a89589e1b3c3409f4f19904620945c54f17907e210c20e8be89e2b22dc44e4f1392b227aa788c6db12b13c3e46281be998710d46618a489e1b22f45ed4f0b929614b2784cf0907460e645724f0995d60e745824f079e0e0e441ce8b009e0f2b941c48ae694930f7c5244f059046208459c4f0390463922780c33b06ed3bfe14887669dfb162c2ca85249df70a7c73d4ef98b4e168c6024ef781da105c1b14ef59dea2b9c1d38aca9deb0e4c1c88ac69de72bcc3038aec9de306b40ac4eef874e012412f4eed963e379c59a4eeb972e18f45c54ee997421cfc57f4ee7834e075a770c7a300ee13643864ec985ea0be40fa4ec3853e09dc3b14e9984ee1d82748c0990b221dac52182a09d1716542c884b49d0f2b346f38aca9cef395c5a04e67903a2e12724ce671c9139c621a84451639399e42a8de71ccd395e6f38b2a9ca306b40ab4e499666346458d4cdf99be2eaa719c0311ca1379e22288549bbf2cfc594833b088a0f026c0cba115fe2ea46c08b309ba700c401783649adf1f8c3f587609ab3207c40d8b469aaf355c303860b15ad355e5b0860915a13546269851e9a03132428f4055814e015266fc76f17352a165c68a818c122b6253ec5f1030a17aa528c87b0cc6294253cc81d103e2ce253ac32d059229c615e876294db01cc0ab4a698ec2290c3d54a658ec629863868a3b83e228ea52ec743103129661018c4e94ab1c9c57b4a518c4a199c5218076949b0d941b182cb0441292619a839504060d52522c5410969290e3b082c30ed50e860de83a108d928ee15f821e93ff0cec218838b04660ddc66f846693f32f5426c85430ec127d61008c48920f0ccc48349e98e56379a4eec85f1aad275e3938d00804328dc01049d5943e27524e9ca1713a5272e50789ca938728ec4e149c1944e27024dfca3f137d26ee51989ba9357286c4d549a39416268a4c5ca03131526265178988930f28ac4c34985940e26124c1ca13130525f6511897c813727fc04d497193fe25c24b6c9fd12d900fe016803e806b27dc01a49278046249a197c2e9065d0156016805480a300b40284053805a014a026c09f0099012e04f804a809b00dc026404b806e012a04dc9f90135006600c809a802f005c04d4015802a026a010ca7d00412756532802093a7297401049cb94aa00824e1ca81004127065368020937f2a1401049bb94f200824d5ca610041268e528802093172924010498994ea00824c3ca7100412616526802093072964010497d94d200824b8ca45004125b6521802081230244010408f811e0082022c0450041010e0218020807f00fc0104035806a0082493c9f50041024e0498020808301040104065924e019246fc92711bd021e4be8086919725f4465488b92fa222a459c97d1165229e4d588a6912726ac4494875935621d2006c9ab001922864e188a090e7270c43949639386258a469c9c311a522de4e188b6915f270c457488993862222372c9d50dc925a64ea89a292cf27544b8494b93aa252a475c9d511d523464ea88d0915b2754456434593a60d12474c9d311d1235e4e988d691f7272c47d495993ba3922256c9dd095903064ee80c092af27744b4491393ba244a466c9e9119907b64f481ec926327a44b3489f9262227a48bc931122d225e4c188969267260c4b6482793ae209a40ac9c1102923ee4df8814919b26ec40a46e5930a1b92454c98b0dc9229e4c386e4914b262437245d392b2174a450c9570ba512b649984ac868b23ec1a241ed919a07b2060c8a50181227e45480c0912f229c06040879142021a449c89f010d019644b806491232244032487591260192006c875001921ce439800c9a9f1cb4392873515f6086c3998b6909ae1c2a477c72711dd31061c38c4092471ebc4914d158db634525efc03b17bd35363978d6e9a4b21746a6486b805221aa62cc6db1cad30ee3958dd297cb217c6ac40fd807203f2189c0a306250c460518310862b028c18a41bf814206fa0e0c0a10381036601380d893b7208c5f2430f81460c3a103c029040d0826014820881ff00e407f423d807608f211dc03b047508fe01d823e89db00f427644ef807a13ba262c02b098916ae05285aa809b0094026404b804a012a2d6c0a50b59035e01380d69393206c5f049bd9036214a197c0ab065d26e61d48e8a90fb011443e499d806635424cdc0331a9d13e602284f889bf00cc26f4055807e01522e3c0ad0b8d170605685c08b8b02b42e245c3815a170a077c02f01dd03c601780f081e700bc079432d81560cb2195c0ab06550cc6055833083ab02a40ea4051807e0142029c03f00a5075e05481d6931f011461d410980820422123c043048d136e01984da844f00c411341d981520762122c0430489092602182488487010c12144e18066138226ec03309b9138e01984e2844b00c4112422180620882111c0310445087e018821e927f02a474c493b805e3b0a49cc55f1bbd109e019842690d7) (q (ReplayFast.packedGroup 6 0xc044118ac51e9a2ed2180caa906023e745da4fc3834e125a7dec019002a010a7cecf9d15fa0e7470c89c517e20cd47de884f1f853f161ab816307853f0e57e839d165e0ddc7e0c233174d3efe024825c9f7b2bf41ce8e19138a31ec4ed8b2e9f3b3e7457e4fbb917a23ac14483c7016605026aec4d71ab93ee63c6870c9f3b0e7470c8f87938a31ec79bcde7165d386640c8735174d0c061dc8301147e2b1457f8b7d0cca0e74421883f08b20f741678c8f1742352c3c48f9d08450c0670c83009e531dc42d387d09987080c36d8c3b0f763e1a4dbc1bf0d750c06577839d14c62a8c50f8aa519861a1c347868d1f1611644e389d11832336c489888106022d2c20d89b710810c0619a843507be0c0270ccf29073a3ca4332884307ba20fc6e583b91f72323c79b8e191a953cde3328dcb1e6d323e101873f191e36e27dcc665108620fc16784231f6f060c2f74fb584061bf27c6cfb313d93ca6332884307ba20fc6e5833507722a3422c8f2913da3ecc784841d191630c42b686331f1a17ca794c6651b962a3422c86871e513ece4808fb186ae3ebe06585ee9f5b2ec47d5c7af174d3d2e4f9888113d6244c4f68901066a10d41ef8f4a8caf01944ba86569e9b398c5be4cc985c23322180c3570786119c1cb84690166058418080d9115e227222cc84308b220fa661ca1f154a0cd43078cc316e6352c5a5843507be0e547a688549987287c5528cc316962ddc78fcf170cd219ac78f4f9d82f2060c31985f31f33164449c4917922e0f0a731c665108620fc1678dcb1cc63d640c18077186218cc7c6c0c51ca13d6633285ee95532aa47ac8b091eb718045864f5995523e345ca8af3073a3d6464889d11f453d6678c8b7115e62dfc7ce8b8d073a2e5c19a8f5b1f322dfc349869116e22bcc7ce8b8d073a17245558a2514d60cd40678fa713da3e8440c89c712b22e447ac87ad10a62e3c2238fa98dc21b8c5ee4fa19f422bca7d3caf31f4b33747d1c8191f431cd45c74f5b9e322dc45bf8af31f3a2e345cb8f5b1f3f379c5924f5b873a27b466e88190e4a3d6c5c84f9d873a172419a873f1032271c4ac86db171d245e48b89f29f372e3c3d78b929f330d5c1ee8c5d17213e365548f8d1f2f18045be4f9585fe1f5a7c6caa91e323e343458f938c022dba7c8c39d1ed70cd47b54f8d8c023e327c7c3590bbf203c2ef86f89f1b317c1ce8b6f16f63e2c4e389c519e2336c4ab8c7b10aa21447c78f8d16e53e3e3d68f5916ed3e3621a8b4b143e2a941ce82030e7e36e41ee83bb16ee3c5c42086370eda187440786f69f1720647bec73516e93c8e3d789da9c6f172c2e6886c98bf18045774aa998be2aa45ca8a27155a2bcc5c68b0d073a1cfc40c89c719b629247914aa998be3c6471b8aa915ca2c3c5058a91162e2c2c3458b131e422c1439f8f329ef317444394f33886a0e8c7144aa99c6e317c78c83351efa0e745548b9f156228ac5c08b9b0d163c845a8843507be21544f689f31202337444083551bb33de440c4aa9873a1cfc40c89c719b629246ec868b14462aa47998b889bb3080c1ce83350e7e20644e38cdb06aa271463d8855077637647c28b889f1315fc6024f878df22f6c2ac8c029f0b336c1ac80cb12ae17bc6098637101e18726ecc203073a336c1aa83dd0e7e336c1ac80cb19e217c425b8dd89f071dfc03289a69efb38dc62f8f1915fa2bd45468a0715e22be43458f2115d610d442a89ed19ba3c2440c872915ed3dd67838ae71edf206463e8de69ec32acc5398c049e870c4c12f4f2d8e8e2d8a71bcc5f163238dc5da4c1399e2336c37c8c1306b138de5d08aff1dd20e7440c89c719b63cb262fce3718be3d0c3458a2315523d845c44f658b9e25627b1c231045a2f7262fcc5f1e8728fc5628f6517693d060fb8d7298bf317c71bcb95144e3d8a708ce371031317e78c8c5f162e2bf41ce8ba70e6a20644e28c7b10a21ebc5d88bad0f0238846aec60716d5317e62f8a0b15223d745894c5f9e323dbc7a18d5d13da33747228e1109ae317c2f58e5d0f3e1c3c16588409c233bcc39a8f749abb21544288f41086a1eb43c98e110ffa1ffc7be83271c6635727a1cf4313da33747c0c7251eff3c1c40c4f439e3221547a084350e923d0a7beca171eba2d527b7cf191ede10d442a89ed13e6240466e88811ee70f7c57b8f7307323dee6b98f7984aa119a7b7cf791e32391419a8af7156a3dbc303839d13da2d9448084d70bd617c472e80cb0f3e0d640fb870e9edf28bc55a8b53194e3d026aece5d1aba3dba7bccf190e4a3cfc21a885513da33747b94f77861a119a7a1c6071e862d227bac819073a3bca7b9caf71ee30e7440c4f6f991621227b6c5eb109213646454f6b87ce3da60ff83549ecf097c12e81dd047d3d967ae8bae9ec72ab47ae8b909ec32e147aec7891eba397441f4f5f975616a45b34f5d8f3e210416582c10e1a1d8c3b484d10b2635527a0c85510a210d47a04f598f121d8441f884118623d627adc789107e2104383856b1eb3061c33e4f57910227ca7aacdaf1e013d4e1808c049ea3111460f4f4f861a0e542334f4d93da27ac4f98901122622047a5c35707860e5c2348161016606340a080d91e9322bc45f4f319552288c7984f47888a0de27a2c7ad0ff93d0e5b38a1b15423c827a0cf3f0f5e2eac5ab8abd146e) (ReplayFast.packedGroup 6 0x15fc2558bdc91bf237c57f839d1fdd404e0ca80b9028140468078e02a017323c5d083352015403e31b85ee9fdf3fbc46f8aff172e401c180500d8db61cac37c4ffb832e3fea803cb7d066a0fac6478ba1200e277c480900b86ae402606586071e7a17c2803c3eb191e2e845be8e030c6e181c2858b6ca0070b7c14448df9fde183c1dc83011ab2237c5798973179e0e145924c67866a0fac701882f0ab6319c4b7816702e20f0c1ab8fff920224525e7cb711556289419a83eb114e2f3c4ec891118f60f0c0cc8854979f0cd41f58e03105e18dc2ad8c671f6625bc48a8167078525ce2228b2492df195443a8972914f2dc419a83eb191e2e3445389df120233741ab881901961d1c5e785f0914f2dc41f58c8f171a2aac51283351c0620bc31b8fb3122a229c0b883571922274440c87470a162d82453c55b066a0fac32a896f12ea25cc45d80651ed60abc47e8c91078e27440a08819000e002405f8735114e233246fcfef0c1e0c041dc8d5911be400c7838ffea003005c4c24fff940a2a2c19a83eb1f8a3ffc42a89ed13d6240465089131b720d5c70183c307820aac0ef80b30c9a3ab443a88f1118240040a04fff9f8a292c545833507d61a3c3468fff13be2764480891118f60d5c1e183c110a602cc6644fdd866a271c4e28cdb122631ec6dc83c110a60ae47ee5003877235641ce9002a00b07d404a8246a0073ff47c6c60f066a0fac7e29003066a0fac70186371ffe3e3442a4fc5866a0fac7e2500393be2764480891118f636e47b5835707860f04429885503f202cc170868f10ed400604082889fff1aac7014fc59a82277c4ec890112223f12633c33518cd3c9e79380d89ffb2a8c50e860f073a3e2c7fac33507d6271c4e28ca119b6244c63d8e031a820f0c42a864d0d1e3fea46fc44511be2b9a787c1df05560a2274fc44515cd237e18083b91ab23fbc1ce81e89153001c06c459f83f20a220f4c44515260fac19a81e913be24041ab8db903f23dac4f1898113b231ec4888cdd088e1114224860f1032167c3a180610c9e05a40b183c714a6181c45486bb19d23a7a454c68d18ad229626b870e8b3f111452983eb13be24046dc81f9066a0d5c7b58c6313c626044ec8c7b1222111c224859f0c9a22a22cfc609086a111c224859f180623145ed81bf0d1a33a435d459f8c1210d42238449066a0fac46f88a50b3e1aec7dd8f0e91bf111c224833507d61a34452cfbb17b507a619a83eb1c06350431b864d11be07a44808cdd18c636e47b5835714b207e475688751162182406c8009016e23ec40c87351149237e1f58aa3191e2abc303850b153d22a67fd88a883d318240f448a99d5a3fd41e3488b9aae142e26b85ea83d311145068a5303d1095e26885ea83d327b448a8e030c9a0fac4178d41088e112430783350a161aac42881e9078e0abc6018ead17b623c44d287b505121df40f58cb514b107a64288435088e1114224833507d63fec48188fd196e23347fe81ff0ef60ad40f48141000e00247ff8d0b114a22a444588df047e095a7ffc087113a2294444871704ad07a645f88c11112236c4498d0b04ae07a411f4ffd98063ab443a88d911ea2f6c4d288c11a161ed40a083130efa001c10186e9047e09627fdc3351ed60d5c43a80b31ff323040a0450b93da2454701864d07d620bc6a08447066a1aac28583c7055e3ab443a88f105122286003800b0ba5142e2238445089202fc0a088bf1182222446d88a1112621d40058d0b03fe3dac15a823f120632dc12bc25904ae142c0264fef9fde3fde3008b969fdf0c041dc8d591fde18047f94ff591e20a227f8c33507d63fd466589ed13d6240465089131f3a3dac70183c30ca23fc445d8d709feb0cd41f58893113223047fa8e03105e19443298d7118cf3dac1578c6711f93fd619a89df13b224044888ff107853fce579833507d60e747f589c7138a32844898c7b105e0f04429876d050e1eb43b18b909fe30cd47ce8357019e05027f7c4451fdb18045924e63873a0cd41f589c71942336c4898e03105e3e446dc8f9d06ae156c0fc80cf1ae222ec474814115530a241e3430187722aa41808a91162e3d6c7318b089f9b2c543d78b109c1f03d47074fa7908621043cf8c189e3f252c5ed48719bb2233437c834110e1376636f86dd10dd0c0655483b906022e545568dd91cc62dc2730c3df086a208c19a88fd122231ec1e183c110a621540cc82e10b0a25fe43c897f0d2937665798b971e3e2d3c1ca83df086a3fb46b98e6113da27cc66e88811bb139865cb882315e63c7c5a7843510aa1a1c42987ad07be0e546478b8d155a289c1dc8fcd08b2210460c82c70c062d847d3892d1cc21d243ff4fed992227447f5cfa110313fa678a819d06f13c7e5568a271e3e2e427f3c5cb0b9a21ba180c60106013f965ad843116613f8e01b803b04b53f8604f80a304bd3f7e16d82e504b13f761708c04908b211431783dd1fb704dc1e14fd399ba24527e6cfd31f99362e4e289d117e222046c54f1586f2339478a80fc9fb30f744214fd78d6611a27eac4c10df93f4e03380691146108c4214fcd9f963f343cf8c1908b13f367e584590cd63f327e8c7af16a53f3e6348d709f9b2fa45cd4fcb94563f263c48a3286071f4c3e883031df13f1e14a87629f3b0cd41f48f4d81aa0d5a180caa90772))))) (q (q (q (ReplayFast.packedGroup 6 0x20644e38cdb1f2227347138cf10baa2ed45618a3d172e18dc31d8baf209e211c5d0876d04063ca47cf87d10dee22442d486dd1daa131231dc0ff203a0eec1de83e907ba2bfc1ce87431032271c66d8f9112ae33c42ea8ac3147a2e5c19a90171742080c1ac86570c76224403288af129a036400485d10c4615fc29646579bea195c2ab8fb4a02f18dc80b8bb4a03b18245cb5017a09e2eba7fed04d03813fee0f582889feb24041ab459f9d5a23c41f583350b3d3fce3ba87d098af332c42981f903320b8462b4d039a06380a6b3c39b1acd3fae68183569fbb1ed4596459f989e3fec2cf4c1d8f7213a460e8d0a9f8b0c243bb87d29f67009c014835a9f4b032c8074fa38f6e0a244788ab31d593be60528ef89f1b26943be4f8b845233ea7bac94109d93d3e1ef8f4e9eab10d442a4e758b121712731ce7509d9317e27284b4979f163c2a248a7a0a618b2372c7810e0d07a645780d881ff03fc41181e9144a2aac579839d1f4a183c3728b711fd63fcc22484471cc51b962ea839d1046183c5e78449114d07a678380ff07d6208c30086e513da27ac4808cdd1942313c40c882f03ee1bc4392876d03d22bbc77988a515e907a607f86e513d6328470186011046317c0f48ffd1c0d317e07f86e513d63284701863d13da337462f90288dcb03fc3728a4b140a2a2c4118e9f10a62154665868f1eea20643558e0315ce2bdc4ef87151ea93dd64118fc507d6271c6508e03105e19347ee46e581fe180441186e503d240747fe8b6e9ddb328c70141e99046405c30081e88dcb03fc41186e50d16317c80f8ff498bf175441181e91f191b962ea83eb191e208c19a83b91bce21540f4901f0c7a380c4ef89011dda0d5a07fc0ff13da33743728af3073a3e8a372c0ff0dca317a7b9c70d14761da270cc60116f5317e4f68cdd18be0e743008f8a8dcb03fc4f68cdd1c3203fc4f686e50d161a1c480833507723dcc7838e6115e11b9607f89ed19ba386407f86e50c12175441183011ee62bc47d98af70e5a3dd27d9c9f3110227ac48989ed1202208c19a8afb10ba2bac784843507be35cc1e183c108ce0d5c1588139027a0b5418880d91ef722cc47c4f7381fe27b466e89f311022404180839d10321cd43a18b29174a111442e8f7316a53d2e1ef8f7a8dcb03fc4f68cdd0dca386657e839d1c311b9607f86e5060137d62ad86568dcb199430785d510461b947838f751e962bac779885d0a162ee2372c9ed19ba18243328dcb0c1e17544118335073a3d2c7d988190c0e0f7439f87430bde17ac3728847207e03a426b8df519de2e7207fc0ff15e60e745928445176e2e3a7cfc39d191e1cfc7da83dd1b05362e4118f9e8a9b18742a6862281ff208c07f8de71b162cba829c1ad0c6526de77c89b6a0a306fc826c8931191362e41180ff10aa0c046c5882310a21ebc6f38b289ea305dc06280ee8dcb2d2442e8b6881ff03fc3728afd073a2cbc5d38cd7888a2ede39a823310322fcc78046e58d161a1c19a830107721b945788f071cc223f46488ae715ee2fc44e8844513b6335c1bb46e58d0e208c1ce8f5110321cd43a18d8b17060cd41dc86651cc2372c317862d0bd617bc47e81370abe05dc5f8891107862edc1ee8069108e33bc3724f518d0e0cd41dc89c7138a336c5f88e6116463d445c14e618cca372c2f585ef0c5e18b40658177018a055c258855f06ae025c04483dd0a8a2fa44234d8b888a2cb442e8e7092e70cd482646e5965a3c041198ba48b3f167c1e340ff90461b945ca8f9f16e218145b883011b162dfc348869310462bcc2e4839d1556289453583351f4220644e389c513a225645f8897310a62e3c3dd86e30e2e1b845ed889d06ee21bc45b813d019e03fc44f4cc9866a0d5c1e183c1019e06646644d8b8c1e2c944ed8d8b169e21747cd4d8b888a2bcc1ce8aab14d60cd41ef8e611ae6362c7f5504f8f12211a826c3e90b49412e2ad8c02a093111452990388dcb208c3728de7208f180459046e598be1824346868f10460cd43008aa314c62c841ce844513b63e2c4e389c519b62fc478a83791e0233940038009016202ec1198bdb06b2256410186e4a08b07e41ac50438f121c32820c9cd181a1c8a81fcae1159e217456f503d85120f2281dc3ed105e0abc1e050398892111c5ed50378ef627d27a3c33b1e8d409621a9024a06b18245644301860240ce8198b18878b0f041e28343028140ce5728b011e0e0cec2228b1120631cd41198bf5103140b62ae85c0a04b0f940de846891bf2a4400a8019002e268a180c30111be409457f839d15fe3bac70189df19ba40ae40c87351751409646f83b906023564815839d2049381e3248e06a04b237c18083b91ab24094815caf315e23a7c80e4fef8b92033c47d861b03c63fba812c8df060240947d2c97316fe0cd41f583b91ab240ac7d28e03205e23f4488902ca05f0fac19a835701964042816cc7b0786185442a502b96e219047018fa59f4a277a812c8df07720c046ac9025203a3fd65108aa71fea40a640c90278e6a2e0a812c445202e0cd41f583b9203e18f43458e0313be27644808c7b06ae2964776c0cb1dd9408e26b85f0a043060409a4eed8c0e2c9c2f884d71dd9407e2228b22a03b18f43458e032037347442a501996ea1ebc5bc50178c022dbc31e8e03202b277c66e8f8a9fdf) (ReplayFast.packedGroup 6 0x130432f88450eda3ed2850c037007629bc84ac20304b53f8e1ce874314ba273465b8fe1138e336c7c8833518c633c45b98a63191e2f6c1f48c030ee212fc7da4459a1161a1c301909508b22dba5ffc33519b6318c6788a5f16c62d741018fe306b2177c5ff8958a1170e74337908a9edb1a1c84a8f6ca13f029405187d69edb1a1c7b68fc9213b2d9c3018b769edb19bc7b680a9015a1b527b6cfc914663db284dc823088e42663db88529edb3db45f28cab8f3a32aa7f0cfe104062aba846cfc9170a28cc6a54f879f0e0c0283fc17d0db13db63378f6c9f0f208c1ce8a5d138e27344e28cf119b632dc63d88551bce21443da8f8710f63f2483f85d51e963c8283fcf91073a0cd4631874316423e747e882031fc63f84824cc0320913f463018b629f9342343c48fab806200cc3864f8790460e7452e89c518f6395a7abc60b15b921ee43d90949e9700bc0198a1f0cde17d243dc0a9015a21ec36c4f3f97622da41ce87471032271c66d8f87173a0e7419a820306b2032c6968f398c062de25ffc6dd0dbe2ffa696c66f0bdd242e180890b073a34b45d88b5920e610d4669907e9a5b0e74696839d10463ce47ab8a5d138a31ec7e888509e730e744118b57086a3ccc42a89ed13e624047a5490b9e6e0c0479f8f391215116632f84589e73208c1ce8a5d138a31ec7d5839d14ba271c66d8f91066a318c4e68cb719e21d0c27d882306023ce47ce8fc92132080c7f18fe106b2300c06985df110e256402686dd0dbe096c01d8bfea1331a1c5158ab117ca2e6c84bcf17111e106c72d4fc986021a1c84a9097006200cc7e4870ca12f0c043438be513b9225e2e48335019e04f444b5095815202b436b4f39873a1a1c79c8c8f07ba424c5528a1f17ca223c5bb50938cde210a79cd0931e722dca849d07d154a287c8468b7692171a1c4118bb1157a28dc1ce8be51216271c40c873f13ba2e72485c39d146a29ec23084fb066a33c466d8f9112162de47c38b9d04061cfc1ac881901a6177c06789cd138a21c465b888711ea0134842c25f04b60b5c1894f87946e2af48468baa921719bc83e85eb173a12dc4858ba49e7f3cdc41190851e7e3e1c8394f3f9e7e0c02848c65f0d321b4a847c5ab00ca25525ffc3351ed63e741ac8bff1ae13f8e26187711f693cfe4118335073a1d0c52e89c7139a27146788cdb196e31ec63188551bce21443d787b51e7e2c848478b2704063f841ac85df019e3f8c41188712071423e5178ab51746423662e841d13b93cfe2308f3ea1173ce47ec8c8ea10b208c1ce906d10aa27b466e907b103141b62228b2ca07b18145bc4f37860241b479b8c57873a40f48428c56a113180c5a54c57873a208c19a8a7b15762d5c5b4843507be1d1c40c89c7138a336c4898c7b1ed6315c6b9503d873a208c1dc903d14ba2714843cc7b1c913d5e411843520fe3d5c42a50798c162d2281ec82316ae2da43a38f329e6f208c19a885f14fe2afc8398b6b073a271c4e28cdb12262fc463d8f6b1e6e182c597844506f23c044ed822b1996067417280871e2a23c405c903c9e6f41cc4e28c7b10463cda836c30120da41e4432839d1a5b34b4842ce711046420c3d78a5d13a2220483f8b52a107214c840c9ed19ba297262bc3c318ae0f0283fc3df1eed41f6337850a9a5b208c19a86a914f62aec5ab839d086a0f7c696907b1032271c4e289d119b6244c63d888106ae0f0c1e08ccb10a611a40b4819905c23ff2696c39d16ae0f7c6478b9d066a41ec40c89c719b60d5c6b380cb1a5a2de283dc73517493d2e4408f4aa0f3208c42f8bb120e6271463d8faba0ee3eac4295077888a2cba83ac65b0a1541b6411906d10aa27b44f9890119ba2204839885f073a20641ce87431e973d2c5ab506d886a41b44f68cdd20e6217c7848a5d16ad41ce5d89071873a2972836c43510462144836906f9fa22d5a836c44510be2cba835c6b708d141a683190671ae219343ba882ca0cf193c832c3ef1061418e1f690338eee20ba6e4ccfb0ede37246244301860240ca830c2db05ca097282fc2b9105d417612e825b05620c4a82dc4470892359282cc9af0f79415e31b8d9aa0ab180458450538dc608b438f504d8bd640fe258902b8abe137280bc93718060804739500b9ea217ca803c607160d0c0607f8aff06022e5c1ce8601200d402633285ea860303fc5cb83011f2d0ef62d385590fa10c0607f8b9715fe0e745da8301077a217481589c719b62bfc1ce8b5b07be402a1dec3bd01fe2bfc1ce8bb30e8620644e28bf1066a2cc41bb823317513e7e60583589f0b032c2f94e6189ae37d63038b6c8d1302c407e43bd81fe0c044348bb3077a067c57f839d0e8620644e38cdb139a32dc5da8ac315062e5c19a83b91bea39845c586891662110444e88890c0e2db40268ba904662ebc12d81f704062e8426b90429cc31a1c7304df581fe40724dbc6db1751231e1018faf06b10ef607f8aff073a1d0c40c89c719b62e5c19a83bd191e0d5c8048ba08c770b6412e43bd81fe2bfc1ce87431032271c66d8f91139e26044ab8461176a2b0c5418a3d172e0cd41f483bd0776407431d860716da37d45d084d70cae2e2c30e85d10b9e17c40658359166207e4220844310e6231c4db4df599b6080c1ac80cb1eb23e145c546578cca142a31dc0ff07d20f7457f839d0e86)) (q (ReplayFast.packedGroup 6 0xe6e1cd83e70bbe11146308e33073a07ac18083b91052109443088230b7e1d2484b89df13b2337463d88190e6a2b6c0e986d90dae061c343842b10a21e5c7a24c61873a0f9c2ef844518c22c847d189df19ba3eca7f7c1d302693e8e1ce84451f4632444e88fb3a0e62c7a7d1ce0307d618dc1ce902e98c307ac18083b910521094430887b07d60cd484b89df1202313c1ab81f701962c843a48c6109ae00b42fa870f0ce21e8a1cdc60507353db63488d0a87370ee41f388290bbe1094222839b0c162c7a1cdc1eb0602218443d810b00a20e6c630901507d607ac41183011c0620bc31b876d20d9177e1f383eb088a422c7d184450bbe38ce3018b1e8bbf39c41ce83e707d6111c2228449085e07ac41183350602425c4ef89d9120224c463d8fb3189e0d5c7b681f710c221ec3a485bf0e1238cc2ef87a30302198436b868710a2294c5498fef1645425e18081eb10c221ec2df83eb1046380c41786370eda1b640e9805120d93e8e73883e707d611147d1908b964e323e1ce8c8ea1031cd45cc502f866a3ec27d1c1eb06020f9c222842f16423e8c58f839d20e6271c6508cdb205d41ce3a388189f471d242df886110f6318401680511f46074c40386d9064e19c433680769a7b16dc69e50718e6a2062836c86110f616fc3a485250db2201c3fe87090b2e072c1908327002e087a7f8c3b509253e8e430887b0f4619c42ef4f8d8c162d726aac4b70bd50f9e0f583011f4611141f38b2f073a0f743028c8f086a11146aa885b10f62d445158ad908363e340e98e5b1f0f16f436c4d5590b621ec21a844507721e4c7c386730cbe061c7c6842305820b2c5aa8fb90ed21d8c2c984b11aa93e365078c8a9f0f1e4c62bc85b107d21c624286d887cf0e7422283e7191e2cbc7f88b2687cf11141f38b2e8bbf218443887a287cf208c3e68445088e10d41f385df18ad21c60e88f8c8bbf0e7419a86e704061cfc40c89c7139a27146788cdb196e318c1ac90a1019e177c438895911b223d436f86db1f0d315e42d887b086a3fc462b8b50a0b70c9c24b4ff190b61e4c4204fe98b9218727eec0c301dd3e8e0f583011f462dec42d84351696287c55284c116ed3e8e1ce84351f46323c7ee90769f4711141ee8fa29fc7271c40c4fdd90b619bc7a5887b107e329c3c98b509f473e8c5974fc9864e200a630c5bf18c13e8e42d90929f1b125c3fa86d89f0f08fc18982589d3f216c4214d678cde196c5c441eb860211641278afb1d3e07aa511cf0f078107ae0f58a4b15160fac41183351ace3e1c4ef89d9120233744888c7b07820f0c84d8ccb03322f6c4688a229f0f292c5028a8b07d6208c19a8e0320c619443298c031f0e24047838f6c9f0f208c48a89ed0786426c665819917b53dae61683569acf07ac5028a8b07d6208c19a885513da27ac4808cdd1942244c7019063078219443298ead11aa288e7838d6683d7281454588230d5207ac5114d6797a20d540ef82ab041107ae1f5833513da27ac4808ca11226380c417906307820f0c3ba876f02ce21d4756896f1162235430b88fb03d608241aa835b073e3f02635c73915e9078e0f1820898cf033c439459f8dc223ea127c459060231ac2cf824e95531dbc3e8459f87d6208c19a839d0e8629744e389cd138a328466d89131c4e31ec701882f20c63ecc1aa909b12e61dd40fc859f0782214c3d78fa28b3f25cc19a83eb1f66208c427909f1ae2167c47486151551093e1ce8abb146a29ec1f58823066a1aa4836824f11fa32444888c7b13ca0f041e188531c060b840cc86151fe2319a127d06d073a0fac6478b9d157629ec19a835701963dac5bc8b2d073a0fac19a8355049e0fac1ce833506ae033c6b3882310a6332c7c38e0313be36bc7f44f87873a0cd41f58f6d8bc60d5a7b5c39d1ed93d9e2ad8eed9d5a3e32635c45910463e1c635885513da33748384c6b873a420419a83eb1f920d5c0658447088a112441188510f5e3d9c6358a5d1dda271c65090109ecf1ed43d78f6b066a318c223844507d6208c3a18a5d138e27346508cb71c0620bc4b987750f9e224479a88db006e3d9a7e9c6450c8e3cd2776caa314ba19047764fbb93b224c430d4c6b989e07e47b58c6b14ba08fc4e388d9066a0fac1ab8ca11226380c4b98fba9f9332444e88a5c98d7027c051874314ba31ac12e4fc1827a04e406c4f87904629ec55d839d1f0e23f46488c7b13a221546f3885110321cd47ee905a9f0f0e744118c4f165a11146f3824f93da36bc66e8f01049e20627b6c5ef0be218dc26b8e0316d2277c3a38ea49e7f074c3694f378a1e12bc26e4f178cb617ba62bca2b09822e6a5ffc6751085232e7e48789114620fa422c8510f5e2e8a22cc82306021aa422c8afb108a2bac78484351196288e4298a078f5e2bda485c3c11fa62062465c3df066a27b44f589f31202337448988811ae60d5c5e883c1078611a40ef82ab02c6063408c82090382232c46a484588b22bf41808af910be281c54684c19e2e19d484b44599216315c4858f3706023cfc22c9073073a27145f88b2f088a3f04780445986023e1c1ce874314ba273465b8f6d1fc2271463d89c71046422c5ff845913b6180c5904459873a29744e3908b0e86271463d909b122633c4411884f0b0a116434986031fc511668458687066a11645158a1f1446) (q (ReplayFast.packedGroup 6 0x280c3a7911286a7206c1c4803300260044007803100422f64515835314361d0440c89c7194220b4519c76d0e190d4e0098011001e00845ec8a2b006600c43a6870a813700cc016860921c9012e0258a2b1466026a025c81b04960e2419989fd00260044011800f0e7a20644e389cd138a33c46508cdb128e303463d8bf1106220b447783fd0eda1de46b888911806222487d88030b3a262436d895906a60d640fe86f321d21434305804aa1d327f44fb802309d2139c43680bb06f23ecc88243538db623a45f8833313ee008c05b83530df212e4436823703da0ddc16f828a813700cc018874b0e1d01b608780130022003c4e1806d1316003c00880131386102404d8609144d34ce019802f0cca17ca509c68b1042215430e842f026e0f5204dc00f0022004c4e1885f0135116620088751239026e421866f00df181450f406d941e0e240098011001e0ebc037802100da447c40c406d875e00bc016806d026101be0878409005a0044018832900de09ec229824880df2174699406d938a2fc41d78fef144e043c2048a0f07120ccc037806d005a0044007803101ea0de41bd842f04520f541e9827b03520ba40ac82a301361a8c29f862d0cca180450f410f9426043c22c50dd806600bc01680130022003c30190e90259116686e8a03147e004c008800f1386445c4d190f30c02289c0e9885f005e00b409a812d075e1164019802d00260044007911521d326ac2df90e90a3d444e1d790d8a1e70044007801321b543760098011001e270c30286092225043e50990f3141e043c86e8a0aa203194441650dd805e004c008800f00620d9472283ab21ba287a087ca3f1046111419d89fd13ee008c1f59101021e0d5c47e890118f62fc448889df137a379c665837919ca0f0c81d8e03105e067444c855b02ce35c2087c3eb1046111419d89fd13ee43d47018d5f13be27646d78c7b12220de466583c30162043c0ca8f14a1eb004c008800f0c6e178c87a4fef805e00b47f75101805e00b41c08387220143ce8798a26a2470eac304898a88df0d942378366a1e7004c008800f21e5448643a891d07fd447e3968a2ea23b00cc01887250e521c2c5155069903e41a288dc819119a271265ec233072232f452e511988120f4a88bc02f006210641b351158c06181c889cf4b144d444620183d2a21f0e0413d510d904611246004d098f6a3422878d0f108d1442e235816b08cd44263da868d10a1441e1828ce50fa544162268bdaa207217c42151019fde280a87fc20507e20d5287ec44b19ca214a87dc9fd00260044011800f0f5a214c4288989089637243948cfea1f30a743b150f78026004400786370c9243d66e589d4a1e7180486d50f1836e03d4017802d022204b450150ef88760dda70dc8231c3543b62ed8958a1d717941ac50e98bf21b5a873c81b1ad128ce3c08a32a1b300b401890d8a1cb289c2df8526a1c71cfc1018d999b322062870c1b3035a0f5a86fc1af02554376302898aa1b739144ea50d986520a1286bc6dd0dbe21b286ac09709f13a0640d87af1d01434e0db86d0a1a328ac27e8988a19f04d409881a303b139d62918e750a4d433626184bd17f1432e46689d8a193164431950c7834e0762862c77b07ee20d2861c78d0f1601da860c0eb06c542fe20f842100ed312e420883f083e10846254d29908220fc38481871a5142f620884131cba01dc2b6883ea177053431950b982f60f6285bc2c307b142d61ea83db058210b2859c3d505820f6a4f4c3330e4e1b6c61d89e9046626341fa8c4d17e21c7c1bd83770336248a4ffc3e513fd42c63e88c73103142be0d086d09dc70f541ec82f31dc542b610d8708a1570c343a187d6a1530fd41ca82032149429e67889b2a02f16ac80b8950a14b343448086f7214720441aa4df9834e07526a6c21b0f1a1e2c1b08365030601da68acc07167525265568017002a2702255c95712b2187431084ab0d22153c4a44bf783fa2fda477c3fb0ef620ba280c6df066e256227ec81b0ede1b6c39387af0a02214427e871d1a2a23bc4cc8da50056155c6788ca1136a3124417909f0fa205cc15b806519d21ab44aa85070b5513f63d7881b0a02214439386db0ede13f42c08d4d136a26cc6868ca10dea20b424f8f750aae24dc2f084c49b9300f48514d4d90361ebc28088510b0213f401e88531bf2067c39386db0ede427c3e8889910f2253c4a28d4d0dea30844f0882d0aa61ab42d54d4d8b0226c624f84ec8a031ebc39386db10361dbc4f689eb13de34346d28ca11c4e312437a8c6d19f63724416882f213e1f4c15b81dd0aae0b5c0b98c031d5a23d446a830f1392081a27ec7af0e4e1b6c40d876f0a0221444f689ef1a1a389c27e86f48a031ebc40d8d4d0f5e1c9c3b789b10a021f424d8c03d0f5e1c9c36d881b0ede26d44d989b11a1a328463d8c490dea31b4416882f10a60adc25f81731bf2428e601902e9a9b1c9c36d876f213e26d44d98d0d19421bd46a6882d096e2a8c850c6370bd537e63d787270ede0b8c16c8cfb1bf21f4a84bcbf1119a0de41bb86e101ee03e45ef508b87563222836c1a9021140be2c09015833e2f6a7d9c37905c60dea65dc5ef0be2061c65d4c439dee310a7d1c74d1e8b013c2914c618e021c0c2b845df8e7e20621f3c017003201021cdc3e707d6323c1cd8445164d) (ReplayFast.packedGroup 6 0x43cc1d4822106ce06140bb884308f232fa879c987191207dc6248988a1e3206430083811dee2752260c00f098143a60f2823ca1cb05344be50db87ea20d25fbc4c3097a2fda100c6db0402436c86e90e4a1b731244fa90daa1cb3d8c5ed8259056a300a86ec2311fbe1c7a260c85f0981080610090db83f62fe286cc1fd066e0d62681cd03189d434641788090ded3fbe3ef86d49fb30fc4102835c9f970fe432388309ba71a4c42a4dcb8cbe20fa51fc4fd0041287e24a84910ff2218a50bc2ff1001283e25c86dd0df1282e21f8c04940718b44fec5990ec127de0c8819310a924d6650892a85af207c417406d86722562018c6371b5100be0e586d080470b8c011402d83ce07741aa402385ae119a009c33f0b9a2562008c0b117f1003e0168a0b005e00c41b383dd141e003c008801314060cec4c18fcb138620346e98023106224d44ef4023805a282c017803106ce0f74011403382a618ba011c00f0022004c0168a0b141e280c19d89831f96270c31b8dcb143e19443298033142e28fc21d880d1ba627f44fb802300da271c4e289d1194231ec440882f10a6332c42a846908ce0b6c0c982b518093f2e01780311ed3103c1b34a038066285c5078a03087628fa501ca031ba700b450583811ba5280e501890f13a201b2501cf69125a24d666e806d805a282c01780130022003c018836500da280c1d68985126a20627d5c641103a20c27b4ca0f06f200b45058033142e00bc018836707ba43c27a6c5a90fad3d2e1f88f689d570fc41aa8e458562119a513c6491c0500b60098011001e436c0168601144d383e2fc851e9457234c10446cd8b021c72016ca3f0066285c007801100261b344e183f500da280c5078333070627f44fb802f005a10ec40d8a2b06f203d409681b708d224b4494890118f60d5c4298ccb095602c478a4a2b90360fd44fe89f7004624246d78ca119b624b44f689c921ce0d54517846910aa214c66582b90ab605b416d819318091b360368a03001e004c0088a0f066600cc50b8383005e00b451f843b0d9a1a1c34c897d104228ac3638d191c1e04b2515ca3f001e004c00886cd0d3225f441086870066285c507843b00da280c1998383005e00b468c89ed13e636bc440837901ea04b40db86c11fb211a2366c033142e283c51f843b00da280c007801300220ccc1c1802f005a28ac42d8021223e20644e689c513a230345f8888106f203d409681b70d9a11a41ee80130022003c2ff84e5108e26244eb8fca945700cc50b8a0f147e10ec0368a03001e004c0088333070600bc0168989223a20644e689c513a230345f8888106f226ec07a812d0bfe06dc272846907ba210462e87831456275c0104d7991b608f2699c2fb08b928de1268a2f87ea119a44fc3f31e99043e1c184311af101be42a8ccb12fd01b6722806e80973fac4174033821e00bc01880331416100c1b34033821e283c51f80130022003c025898500da28ac44f80331385286e1ee8637106100ce5178389126a20644e28bf118f6273460689c71942206c19989fd0066004c0088023001e00c41198377089626ec386876d0f0220b4417802107fa0fec3d790b110a21c8c2a98dc8926b1cd4517489f80260044007898500da28ac7e58faa80db0ee40098011001e01b44e18409113e253c48c800f0022004c4e182030e7e0e2419984611032271c4e689c519e2336c7138cb718f60d641aa816f0802018c15982bb04be438c7da88090dba26ec50d8a270c0e24d4442804d01a6131250dc0130022003c354885f1d5600843ec8ce90a1216aa44fc2030e7e0e2419988191436271c4048cdb21c60d6444f83549437003c00880131386080c39f8389066627f44fb80231032271c4e28cdb12ae31ec5f8835906aa12ac44f90e3101e1b7c36e886d0166033c05889d51e963ecc6998a27113225f43458851123f15fc311489f82de003c0088013138611844fe80230eda0aec200891f1d5a1dc451b885d108101b6101873f07120ccc1dc846113fa008c40d8819138e27344e289d119e2328466d8cb718f62fc4477835906aa0ff404d8c031ae2224447a88bb1daa12ac03680d3019a04fc44f880f21c61be43b784a3098a3bbc7688312895711341bc819d10a9026e3bc8fb50aae20b2036c38904060ccc39f8819138e336c1aa83fd06b20ee445d806d01360d4e059813e8137206c1c48819138e328447780230666336c1aa83fd13fa20b43bc8891115e271463d89cd181a2f6451b80130022003c4dd90fb0eda0f741ac8bf1006600bc04d8a270c02275406c80b7016212ac1bc897d085e1d841ea86290bd9026e50181d310c243744fe8033005e004c0088023001e275406c80b7095625f432d85f280db0e2410183330e7e20644e38cdb21ea0d62025c06d0096026c1a9489f866627dc01189590a021b7443680f7019a227a04dca3f00da283c04d8a1b002600440078fef0c16262a819c3fb206530e622680f906f1026e0098011001e026c0108c390e9a434261cc389006600b40098011001e00c4293859d131213f43d7872d145630e48584fef875e3fba1a9d0f7144d026e0098011001e1d3c86c83af0136262a025c06d021e0ee451f8a0f005a004c008800f00620d4c19490e5144e218402589ab0e9e09fc74682f9049143961a980130022003c30386091356)))) (q (q (ReplayFast.packedGroup 6 0x37444468883154a02b40548dd70da22ad454a86871c023dba4fccac513ce2b0440d89f91ba2223405680a91bae1b44343885113da337440c8733156933661fa833306ad27e655c887b1be2388c3d68df119b2279c5608ac51036220c5528dd108c2223404580891032271c65089f90eda27244178a9107ba17bc22e918522460f524fcc7ad13f213ec3b0902b111a220c8b349f99be2220c55287ad111a02343c0918513f217aa66cc0ad01561c9439e8cd89be33744230887b13ce21926e8c87b111a220c55289e7158202b40548a9d10c22af43a086d10d0e2a546f88819138a31ec8c84db38c8e19146014dad85421f243b1495b8036055a446c883154a196c4464883a34236cc54e89e715822b1440d8dad015a02a40458089011a21ec4308abd1146180c368918515421a1c78e8e31152a19042e48f891ba2220c4ad4f899036290404e808b011227ec04683810756206446f89c7138a0ccc650895718f62fc425588312066186c428916507fa3e226e8c0ad0152029c09a8133019617e46e885e6a34336cc54e89e715822b1440d8dad0baa02b4054808b0112023432891a5105a277c4ec8cdd18f624c443d8861157a228c36891850d0e3c747188a9510aa17242a688191bce10bc09b838115322f9c8d051a593ce2b046d98a9d0eea2af4430887aa3470fe470ec653106136ce56289e71582206c05680a911461b443438db313ce2b046d68ac5103602a405688a30da20224045808d230a3c7432085c92346375c4f689eb19ba328440c8d69156a1cd470e51a38d0e02b405480a7026a04cc06585f9152a180c68c8aa113da147c4af84b70bcd468605480a700ce467e09a8133018603ca8cec38d06f9312e1828c4aa3371ddc18587d2a3331c1c38682710ead465e3db844b1379465610a8366a3271eec4de5175938e206c8ba5191956a2b143d7918f903621428c6c81f07ca20ba8c5c0f106cd460e1fb84669c5b15dc2c287d093cf02b4054918310f6216c4f38e2ca31315043165187904610d46624e2f861a11b2716c85f153a2b147168e2ea30b02b405486990da1460e32f888c9c5f2b147178ab110be2a7455e918513da33746eb9182a30b022c044808d10aa215c55c882310421eb43c48a991e3a1d8c32f904f079e32ba8c1ce31103138be7178abca303103c6c14e2f90be2a744518739015a02a40458089011a1b4434c8e2f1e3945fe3008aaca2fb0ad4233517b8eda1f3c8bcc84707ba119a8bbc15507b145ae3b7916b0de945d66508641105945ce1ee835ca2e324d4234516f82aa18ca8b6cdab10a545ae61089e1105945a64068354a2cf17ac55242439d7e090a822c3372089459622587b710ad458e07585eea2c31be44088358a2bf1e2c26787610b2e12d28aec3290ffd456e20e8be8a2b3103c1e9502b97aa40aa8abc185133a00740785155853e1da28a6c36506c2060c8a6515386c24546205840d00ed453e1b283610e121c2c0c1856d229b0b3c03b4c0f8eb20b346078e7aa2970a741e982fb0ec545261ec862b0ed1451e16c9098a28b20b4418877507de35c24f8c3d507b6061c1608076926724cc4f851438ade061c03b4f798b9e3de28a0c17502ad44fe89d86751cb633bc89ec41110813c36311861b032e059c786513b908620fc2098ceea2732fa42108842a26f17cc3828366a26b16fc3674d898ef23622899ca95002e005400c89caa2632174897c329100d3f5e7eb86ab10613f5e4f288811fad44b64298ccb13ee0b6c5ed512b8b7e218436c5129805600a437e512794022a1c75651258dda428a891c0e501da0562864d0c90c5d262e5448017003200544c5511f86660e0c1bb4c4b86163012007c00f189542f600790bc9887003c62150bf801e42fa1f3c00f07cd32ae0078caaa187003c861488f801e223a790c00f1e4135360078d4c9a53003c6944cbb801e32ea7d3c00f1f4d351e0078d469f7b003c7de4ee1801e3b827aec00f1eb93b0e0078ec29df7003c77d4091801e024274cc00f1d3129460078a50811f003c0474041801e0102049c00f0125010e0078042808b003c0224e5d801e39723d1c00f0f45396e0078e5a9cf7003c73d4277801e09da72ac00f1ca9354e0078d5299df003c6774ca7801e329a6a5c00f1a95277600789dc9917003c6454d25801e349260cc00f183130d60078c34987f003c61f4077801e01da60ac00f18292fa60078be8982f003c60b511d830e05ec1eb49e9870a27a288acca112b220b46a084a30c9a192476b51138ada1372882c55f0a8543de0bc8156a1cb003c87b885f13821064048911321ca441488b91151375378e0c28de30cf94456007884701261da42b091150a85445e15f82a0a20b10648828360a227441487b885f138210646448363222643944235113801e023c4b88185222a05641ec82bf1cba444a88ac665222718044ea5105a1ee217c89189c0a1f705f424b50f78832439442050f58302075a878c3890666397e72f8818a02b15dc80a50e59376272c00789bf0eda1e243c8897117d21e0c01090f113a6261c0478091071a43d421d845d17a2271463d89db10a6260c41090e5197d43d63c1802121ea26fa879c9d50c022702878c9bf12e213044c3873921e243cc4e550f1a1e22702879c9870e72271c4e28cf118f643cc4c189db21eb1ebc4c450f38842) (ReplayFast.packedGroup 6 0x274444089c517e2271c4898ca1103e0f9419d8cb9231a3fec78083c30782156c0b38d710046079463443538c42186c0cc8352a3831d3c40351bf864e126a8dec0670ffe1ff419385bd1cb6322c42451bb835e0322816c587205946e64f589daa36f111419d837ea36b040404751418352031c8a051b383961b4a6f5c81b1bd546c61808b02a35f1f0c5888b19235b13f458a51ab80ce1b140e88277100502f605e813e90b325644f58858a35316545564c0f80ce150429c814d02aa01dc6078090a34f34747aa51a598f624c442a88510c360b9c2bf8d64a3432c0c19d8b00a32315842a24d878706361a8c2cb3d04062ba28bfc0710d09459e5a1876f16794596063815687cf019c00a83e6a2bf1b6c8af4d358db634d28afc71d0e561c9c57d4e079c0e2dc43208b7ea247040c0798134a22f438c31a862d02f6159c34250e38b0e15742e250d1884e18d4316817b0ad61a12854c183085941b60338017003200544e150678a4614942b284e0a0c71db43b08cdea0a3013c142503b809e0a0a3e3c2f900d7019c035439b868e0e6a127c24b049d03fe1a380fe8f8b019c0bb80768cff1f1404c87c68cf719ec039867ea02f029480b439b84960e6a5fbc02917ed32f639a8cbc83d70d1c0f55037903e40ea7b1c03b1ec5395e4118e568a5f14bc8af502f873a438a815c0a120a13d865168f609e070ee47814e69904639a27aac8231ea93d2e1ca8f4aa02b207c8334ffb903e418a4fac72b13e93a462cc8e909ddf1d1c7774dd7903e375a7dec72b206d3e2605290149edb20847b64f75807a40ba6f3c8231bcd39ae4118e6a9edf0abc7fd4db78b1e36da7a9c1f1222d3b36063906c8b13148c2c485269b8f019c00b80150032262267cc067002e005400c89d29563037c0644aad80ce33e2035c0171f79019e0358aad00ce371a550c21f0e19228e204884281571ec47ba4067914602ac55080670a162ac2737c4451e0139b61fa8ddd8706377271cc869107d38c619c80d8819b03341ac487ba28e21ea715c01b01dd381600e81569bf7300c80a404b903e0fac0254df38d1a342a6f6c0eb1bc30eb41b24dd787d620ba6e6c21b1b270ea41b04d398876447a562c2b705660962033c067158933de0f88220954b032c0964a9d910a013412e4a9599ee147a546c29f0ec52a26075836693f30fd410190a913be43444f4cc211a7124be00d80f2918f10c46c94883875a03ac48240ab80d638aa054c76f13d1029e234846d05b20c42046c01f09c1022e199837a81131b7c0ee86f680cf01ac55680671bc101a63dd89bd05c62a42033c069138a2fc44e38cdb011a022c044888311be019c54e806b155a18044518aa51bda2a5419980a7075e231c54640a7815602a40538133026a03d46eb8df306f101a60358aad0c122a240348601103237b455240699106019c54e86e700d21c9439f8a8d075e27e4497488380ce2a744418aa500d62ab405480a70c1238126d8ccf10de923861bd88e104b5340600e80ee958337bc4294abd8c9236a255cc2b5057611b255ac2b306212a66443804c93f327e41124a918db61c7a446c3a30bbd019e54a888d151a019c0568ab494831dcc6b840ad871610ec36d872b04661c7c4cf8c0d121e27bc71c90ee80cf2a544468a8d0716019c4f68cdd0bbd019e0338ab4813b1e0c42340678112022c046806b155a2a546988f1d013a1eb44468a8d071610ec230845d0f5e08cc55e8ab90f061d843b185411a02019c4e28bf1223e3c045488cbf1531027654a888d151a10ec0358461015a02ac560881b013a36c43b78a41157936c654a8ac110362234546843b1b9a2af46d88dfa9c471a1c3174dfb9bf639b26e6c06b152a2b044468a8d013a206c21d8461015a02ac520cdcd13f7219c401409d9582206c54a888d151a0e2c21d806b155a290404e89fb0eda34044e389c513a2328463d88811b5220bc61b8d19199605cc32686af07ee3d4c2354dcd8f5a214c55a89ed0db61cac6bac2331cdd27e605580a7050a07bc1414971850a0a0c0f78224911b01ac5568a95111a2af44fc87ad071a34044e28c7b17e2271c66d8cf108761184520809d13f6228c55a86db0e521ee43dd8ab91aea1d3c55089711582206c6c48c371a3222647eb83f707f235c24b8c089011602340358aad152a34c478e843b08c211743c187610ec61504033862f0d0e3464406882306f22a6407a829f197e25c446f80c91d9a0f52033c08900ce373400d829f02ad3736045806912e205541504d318d1634c26dbc4b309f135d603580ad01562014400878310cd27e654a838d13f227b466e8d019b9a20624fcca95071a10ec045808908c211740468853137a215c70d880910422b043438ab915323c74451862d0c5e15040aa8971053e45641e988df07ba2ad4394881921e227340fb8c0d1aea07d24f3c783107d223654a8db10f9a10ec0358aad08c20e345e8873910d227144e88c7b110226f442b8ac1114620fc421876d07ba42c435a8468910701ac8bf487b8f6e1f5a035c88d015202b436885f710f6279c55e8883154a27e4550888d015a02348c280a700d6340429285430fd61f8c6db49e791062a944fc8aa1111a2b142858ab113ce2b0427e8ab49c031db46054df182da11a26ebc0cb06ae03ac5484dd1822211a24fccac513ce2b044fc8a99103e)) (q (ReplayFast.packedGroup 6 0x131c29092b98aba12d295bc07724c649c295ac3991a762f8a959c56b24c54ac63a59210a55f0d0c46652ad979a03ac2f7856b1cba42fc955c21706d14aa608283e6a54f2f345904f2b82723caa7bbc3a31eed4a9608180c88607271c4e68ca11c4e35048198302a5472bcc3a18b92a54323e4053529f837a0fd45f180a6a53b1afc2f5529b863a09ea94cc01913754a5e302860315a14a561fa8468a51f4a2c947529399162122948c2ed100532d641f8cb51d3d4a3e0d9859905f64a3600a8019137d4a2e2cc81b305f6005a944c3ef1db94a1e4698890a50b1d0c57b5283a3a61b5a940c07724ff13642f54e559caa03c40388220a4fb328475d527b858a0cb293cd1f50bdd49de10a8364a3b308748a6870c919f13d42ff42dd8d3a4762155c7c3063e20020eec1dd05ba0aac4675275875e074c097527385d60cb2938c0e706c549ae40c86010c062e345b1926b15ea49be1c88b26a4d70e049358b5124db0e34593526b809e350c0e98105120a039c935831d06460f9c03b84f50d3e16cc28f856b0da149ae0278d430206074c48280e724da2c9c07a827b045249ac2488403236e2cf2936c217041a01dc4c385b909e6131c28f526b809e350c0828aad05ee13d42d9845f0a4a098c845526990320e2459352678c821882932c7f90fd60b42931c417082a01da930c233164d497e317862d029a14e403b504b87ea008c23383551d560934467c23d119e0822008c81b08761c5c3708010945f0fd440d892d13be27b45178469139235a415a912d02da412a92ec4110b41496e92d8acf071a2b2a92dc3a507262c7292ccadd074a2d526fcc6d91bf21b3a92bc841107e19dc85f401187ea0e0c199885313da27ac4f989011b5e3284440837706f235a45f08eab06ae00b40b8855b002149563a190b0a4a7083c38552518ce209da927c20d06c13f4e421883f196b1e6485f4a4994921b6c65a4db3904a271c4e28ca118f6426c6d98fd30f6a1a444284fd388923fec4128fd3113245126d9c9c518f6426c4e38ca11ff6209442a8ccb0d2622645ed8db32289481e2189206a49b0a6c00b490b886a242a925ccab108d492636887f70da5491e1ec81ab02b14916203840500ed490e4239241882648fe2088076a47b210c41f8413195548ee1b08dd506cd44fe42d913e9acb214c6658d64a2fb0aec8be4e45856e391291cc38b067a08ac877523782b201dc0d5841105260f4a91ac38106ca3c1a919c7c10f860052918c7610ed20bd43e0900098e3183c53c8c70a2b7037c2f75081a2b6420457a515b8e521cfc57b406780ce456a8a1c067228527c603389f0a29b019c8a6515380ce454a89fc067227d44ee033913aa29f019c8a744c180ce1302007c067001d42f603390bca17f019c85f4cab80ce32aa846c0672119430e03390c2911f019c4474f2180ce3c826a6c0671a9934a60338d289977019c65d4fa780ce3e9a6a3c0671a8d3b860338ee09ebb019c7ae4ec380ce3b0a77dc0671df53a660338e98802f019c00b401580ce005200cc067003139760338e5c8f47019c3d14e5b80ce396a73dc0671cf509de03382769b9f019c6e74d6180ce35826a9c0671aa533be0338cee994f019c6534d4b80ce352a4eec06713b9322e0338c8a9a4b019c6924c1980ce306261ac067186930fe0338c3e80a3019c028405380ce014a4c7c067131d01de0338076982b019c60a4be980ce2fa260bc067182d48be15d9120a45b172c2e68bdea4570d541ac86f902de156444852298e52081462482bb06a9489e36d87290de948963c18766a4471afc33d522180ce199c3318076a43f0d941068040a43b05fc860521b87322f4a90cc0eb1885485e1658224a42b0b341b3521380ce39743d3521180ce086c856870b0ada4532907cbb308762d5a906cc4d17e2477c905c81106f548265928233171d481e1c68c691031454603391509887019c86083651886481616581870851480e16782cd06d1480607391ff87560d8a8fec8ad118947ee2188c68a3f3019c5f48762a3ef019c03b8c190a6a18b27f7c7dd1fdd40060338019200133ce03390bf0f2639f24cac0c3021123960d988e491cf0e14119872b0db6080c37c898d132a31345f888e719222a44390837706f6437412c835506b2160c0cd82b308c605bc44c8cf2a3eb019c336867100ed36ae6d58a90a3e7198c31951f18876215a8f3d1e3176a20745c551e3903620845c44a819762206c5d9483d80ce44e48f291f10eda1e243c1883d17d21e440bd81850cea479c8f183d9180e0d9c1c0829f03ee08841d68a8123e62ecc4108b86a3e720246ccc7391b31479e89c91e723ca47ba8f8d1e722724794420840f23df3c145a351ed8ed21d8417a82a0a3d7019c00b80150032260a8f4c60116fd479e89c8f1923cb019c334866b217e223a89cc067227220fa8f1c067081e223c421818506c5478603384d70a161c1c3858a7d0ade0b3403b51df84661cdc39051dd8b1e12cc2a151db803e14f415151d980ce14e403b8661028e18ba8b2c1a922c9475e36987f10da147560fb82d0a3a705f40ea51d18c8236a28e7c14d07b1473614b8762a3971ca4588503b8e9e40ea8e4c5d70df1235e1c98b00919f235c4674e4b904a392a8e3c233046e081a8e2c3f70616119a883cd71112222644698907220d470e0e986d698d3) (q (ReplayFast.packedGroup 6 0x4e6e58981eb16814dee1808b4698cb31945084475844e4d7c9bd92c102aa4e5c316847508a64e66351929888eb11d49bd8227258205549cb862d079a211c9af845d1a660264176809109921a649c2886710061d429cbc9390962024a9cad3391eb14e4e09385eea30b4614581539196620e2458c538f8c0e2e329c6c38916554e2e2f7933925814e2699c8f16a70f0eb41b153858a3215942e0537b88ea4b040d59337a67217ba965c22305a12f0600a802088eb089c23a842726624dec316447588ea109c21782fb08a60bb4319862d079a211c9654bbb97762f02965d367096e1c9499b933525954e0e99a93819c522eba23ac475084e4cc49c08edf14d94e062138632a6ff2cdc9bec601167529b600c801514da13829bdc6a30032351e00a89ba88eb11d422b8d4708e6211a9bcc85d10054dde87b8846a6eb05e48b25369975e208c5a04475884e18cc3168475268e10bc25b872525974b2c5bb5339818a4cb2965c687175a337c34c9301259621544f68d0d0dea4d0223ac09526d20bb417d936710061d3c9a39339268611cc23a9320a6e7337c417537196f64dbe3008b94a6db1d3c84e536b9e122064989c9c719e24c4a9b4c4df09c6007453653678a321594271536596e64d063008b8c88eb4c0421784b70e4a1d5428c847506c207dc9a05363a4d62dca993c07300ea10a2979c50f095e137a113d2f326be005c99393452692089a9a2c70326b147565a883f5161d331610882d0844f4c9c11392c1079a211c97989390c5a1a1c0a6935f002e114c17682f305f6007c21784b70e4a33148b1934523aa4d8a985c38d1c69475639284b709a61d3c03b91d526154d8e26e8565266d331699a8cc4a6774cec4e2536193da33747bf4cc5975e33149aa5327a5e64d7c9938016a6bf06cc0d5862ea6bb0c345a8535b8c122b8a997d30d1aad4c9e9a48095044e006c99392c0844f4bcc00f932f044e1c0c9ac801702a606cc31889390a720a7c26d87630e921f229acc2f726af0a640fa4227a65e4bcc00f84b709c2109c26f80750aca146c113862ca68b4cd49808baf173621544f68d0d0dea4cfe66f8bac844f06cc00b82ed08a60a64556933f06e207d4113874f26894d5692d8818a6134c0498453458d3218cc43483cd10914cfe8aa93010d0e10bc3929335268a2ddc5d7885513da337440c8601070209ec34c81f7267e2e329a2d28b26714cd697d9344a6672bfc4468b5aa65f4bcc99a850f265e1c0c99989392692005c0d99349002e4d4e0d785fea6a335644118b44a69f2b1c8188acaa6972cdc3028acca6930bec1798762a6674ccc9a581b326914d3657f8b19073a2bfc5d4903116614d2e31881472693005c55682f303e94cbe00f84e1084e4cc4039932ea62b4c544f653479ab24d169878bb4a6872184401534197364cfe34386f9131a31ec42a933da5962df299dcc7b10aa2eba99cc753266f200c34c8866a66b007c26d80730abe4cce9979331836606ac318532f8036055c319532d82ee055a995c74b26414ca61808b44a64f055c0bb85ee99030cd46405325826204cc0be80f2a6474824579532186022d02979d2f3263f025c98ec09908bd4c6e6458846a6332e5498bc60915c14bd64238473107d4bce04c92f521920f4497987030e964bf298acd0d25ed4c4e5cd9311a6021be4589820315f14bce35192f2a61f206c5d6447588f211d4401530d87564302979d2f525e643241e8801f0e4a18b4298858f0a7e13743a7930ca6173c24980930aa61b12dc04c8097003617fc2f78109048e03ac0fa81f726023c1c985c8192613271c67892f78df22e6a979c6a325ee4bca983cff716f94c164e289d118f6220442a8c0716aa2c4c1cb8adc93f70cac4fd53038c022dd2473c33311cd4c066ff8b9aa5ff343497152fd848e07d297dc81b175d4bd604b92f50e064bec86484d709b20f441e6814d03ea01dc96882d106461d5a97dc6a325ee4bd297cd1550cfe166a97bc7030132007c316862f0a620f4426d81f50e9a091a97ad0c907a20f3476f8531029a01dc04c80970ea61174105832305a14bce2138edea5e3211c41f840910d14bbe27e8b8ea5db0d841b383ad01e14bae3008b92a5d30e64973c33320614b965a58605159d4b8e37a8b9aa5c32f844168b4b0c922d3a96fc41300ed4b762a9896ea12f05340c183d89f53425c466844b1f514b6e0388181030a006400a803f07ce04b44c586050c1227548fa89c09a43053431786990d4a252400a860113aa17bc07486091315294614b92d900ee0534659829d053e1d8431a86330eda1a1c34c86a5183229444f8928d00320054836842f13aa270440d8d20a5b30a5c14e829f00e614e496c92d70ec21e2c2b78be90c66054c0aa928d0032371c8368a3f947e261a96cc539052e1a8c96c8c1b24bd4b6629c8297053e32cc351859702aa497c049856b09694b5e03b92d58a723a628e7d151239d4b4e0d781a907b54b4617b845ca59f2e9c3208b82a38721848e152cd8e522a4463b8818a597180434c8b96a59311042218bda97ff086c1d4836893bb217c5ff89dca58f1a8434f928d802e4a327c3c8611f0d4b162b2856b0db14b0e20f879b10814b0686489390c654afe3328fa7107e1e2465581790306432431989390be54af63e087c307cd4aee40187fd05d20af43a5832a8a43) (ReplayFast.packedGroup 6 0x4f960d993e4a8271d4c989c227069a48842f4845b0ad610bc989870327aa504c202832705a20a5c78394199626505e5d18af925ce2caa9a6cb3116320ccc9a654159b6e17dc31a5413844e0d34332931309ae196c433940d21ab500c86a845ca81b02649c29290a627089c1a692210bd2116c2b584b70e4a3cdca06845308aa1014193941126260a5c4c892caa6274c4c7bf5311938e33c49885411a44210149ea930d057e0f64313940f9d9a17faa06c2270ad6137428c8f37069a199432d88672522500aa05c7690ec614fc3d689bd2519500e22e81af036617fa9fed33f1032271c6d88b9a869b089c22d856b096e1c944cd899d0e06146c28785190e9a1d249fe866100ee467c1a6534f852626ea8cfd349052e1d8c3b484738a7e1f221a6c65f0cc218dc217933508e62eb47838f7f2806271c4e2895d194231ec589883116ee2ebc42a868708ee0d340e9919e869b0d342f3860510264d3a1a6c34d01a64d3e9a78ada88e7197c8a8915327d20d9c23b886508e60eda9fed40726924ff4a05853f0ed20f4431a540ba69217fca04c1af07cd501e5c894058c022ddaa01cf7f138e32845898d6916a93a4660c84111f4d11ce09486d688b7089c22d934908e6007c99d8e9103660062239c45b26924f4423953fd8c4a1d842cc87c888e7116c2399349044e4ff426b931f08be06bca00c4f90bfd4ff64ce850f26a6117a9f1c39120614cee00e854127c5116e239845b09a2132c84e531d8cc201da22dc22727fa196c3329347244217a423984d7263a06cc34387030ad618dc21787250d464e1422d875708ae117c5ff832305e64cec16893bb07ba21544f58ca110624ffe5b5846f8c0e2e5222dc1b30e96116c2379320a7fb4c740d9822708e61c0c2b5899d0e9a4ff460c845708be352c645847d05e60b429fec687085e1c949f4933b1efd4fee3518016a7d31a649d78684a63b089c98e801d27d14ebe0c2818706cd4c762398227275e199c26b931f09f24c729fbcc7d20e52ffe9318bfea75f11cc3818227133a143c28c874d0e924ebc335931ca75f15ac217845727ee06143428477275e4fe6931836088ef11dc23c86d6a7ef115c217846f275f4e6c9d753f583ea02429f9cb3716fa07ac584501b8b3200624c8c2951322005a5dbc3eb07ca2c1223acb45165e2e9c5db8afc88e711cc11384750366189497a845e88eb11cc113856b1e6e17fc0d793d288e74fcc343822708ea19949a38637085e11cc99f901b175911ce9f981b30d46089c23a865b270a199434385e90ad610bc392845b27060e04239874f26424f0e931836288e71c9425b842f044e11d433293f30d0e196c2b581b30d464e0c1c09301270a116c91085e909ba1d5400c82fb05e63f24239847f24ca07dc10b8273026a4f0a22dc45b10ce4a4617d9290a7e7089c23a856b1e6e199c98ed3f10bfe24e40d7931ca7e317fc8b286349a8f006400b8d46a7d312c49f15149a67e45229f2c097035624e431a4475844e15ac25b842726ce266c00e847527ca18d40d993e927d54de61939378a7d3306439282fb05da4fa43a9868726020bb41799369085e115c64582d103ee085c5d7930910aa27b468693ef8df24fb69348b0ea7d34de422b53e5844e15ac271851b096e4fa49f253eb8d4600629f4d34727cf4f9c5d6501b905a406c5d753e78d0e18dc21787250d321a140c28181279e4e0c66f83810e9e04d477a53e5844e109c4cd801d27c711d431a4e539ca620c29f0cbad267e4f3e980882d25ff4bfc4ef53cb938e4526650882d175911d60bd81ab02ad089e1138475279e4f2c3819349229213449af84d727c24ecc04993a4a7c34d24613925f0c5e024c14b83cd0ec60b443f387c8a7bf413c2088413079601dc9eec55f0ed1452623a93cb26924f3c11393dd03664f7c26a84cb22914f7e9ee81b3279e11d49a493b3044e4eb43b0859900324e969d289aaa7ab45441b353cba7aa4d7c9e793dd279611d411393df09a613248a4d3b3012611746908077052e10148a453dfa07e18cc1e88768a7bb4f3c23a822727b7462461393d9808201142ff53d7871a20629ead3cf08ea089c213933122de18b49ea87610b3200644ea80930d3218044a453d585f62f5404853d3a692117a9d2c01527494f460d9845e92a7254c00a539fa75a4e7c26d53cfa7964d7c22f53cda66e18ba9e5d34908e94f261ab8b02a78f2d1c5d48bb316322f4c19a8f6aa7874f1c4f693c326a221529e3cd0d19ba1be440c93c5964e0e4c56c53c397424e444f486f894db109c5368632a73f01d48f652f585f61d8223ac22708ea4bd49cf84d127834b049dfc15513754e9604986070d3225229cfc22708ea1c0c97a93a5273e4ef434c86a30032005487953bd984e4e5c31653a581320bcc176893922de18cc04883cd029a133c9d253b3802a16448b7504b805a412a97ac45725ea4eca8add15b1aad4eee9c88818a7732e8c3d78baaa76f2e445d693b5906219245bb53b3a73e117c04c893908ae11d4381842f0c5a18cc343933908de4eca99dd34726754ece9a3872516262ebc42a89ed19ba4e3440c53b186d24ce431953af968e2cc419d934ca75b157c25884daa7572cfc3d78b42a753498c1b353a79e1220629d2c2d100ed4e8e5a28bb503d62c5a9d0c46916a94e7e04b893926614e7619a83df0785)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48d42f753838b2624e2621d383285a2eba080c101283a310ca09874f0abe137ca228f589887310c3aa8101283a279c69288470fc6514c2698f59217e060c21182c123f143d65998a6d88762c6a080cc43044e12dc392810114da15ac4cd85e924424f8479b9413064e513493190f528c21f8c24b8d45034e17faa30d45b1f8e51660478107019143d62b592631336488419393e11886089ca2c87e3092e124c1d590f4a8b315ac4cd92210bd21d8c15f93a894db040462184b70e4a29b44538539084e40fca0994590fce1d7ca35944d28c217baa35c1cb2255518607680e524c601dc662808ea8b3310c53688a70a72504c21384b70e4a516c31785ef0d3a513407680e528b151361808b3d15d246145818b3f073a5132536d46114d951a65a38bb516323564a27c3eb078d29b66218725289e1eb43e192330f82005c946898514da4d449e686871c22518e1c89132a89f310c3aa85190202514c2698cd78ec617bca22853f2886512c14882bd002a4a346e391eb26862614180916313963bd466b5447888a40c2a21d24d0ec5040662184b70e4a510c2b5899b0bd248849f084dd28261464a23809528c651a4314875f289e51ac04780c9149a04041db546b84224bf2a34d465011e054431a946783620322a32c2950ed1518e4339462a88f219ca3187c324661f0400b89bf1386274c4c289831382511c9a883e5074610d47eb546394e2200aa21d44328c3504c3a7855f09be517ea2285eea8bb229c29c809528b618bc0d8869d019250fc4fd545b828e0544a2cd43f00ed510e3aa850f2886229c21385ef0d4a18bc0bb9457a2ca17faa21cc4328861eb43e192330f82005c8008dc719f244cc4c383a328ab08cc966544398861d54392945309a617bc9e694450d0e14fca215453884e1d82a28c301168a2d1c7848d591c21513e1808b3d15d2461459f8f09289b2064a24cc2f2019511e3e19233251a40048f5944719f1510e3b19449249a512c148944320d9512e03b82a101c60242a24c0ed01ca01dc7e389bf13a626144c19447a6a23ccaa22c62d246a18caa21c015200247ac46f8987176e323aa20c62f279a1f14062943f9f8e023aa1ed33906cd468672091a0a8770eac09952ff888a2c828f9c20315cd310e621941d284e47cc9c484e100ea109c31980731ca2006c152874f044e09140d686a3282220fc3f192fea7134b047ac9235835a4ce28f9cc43283a509c81f84dd09be18cc0398e51018a3d62621c725246a1a1c621874f175e50dca17515b83a644aa73bd4212705310e91a8c4327c2137c34d89390d3a4e243194c43a46a1a1c9b4872522b6146c3a7943123e6134c5d78e771efe20648b180eb0702310a8f9c68728624da44cd84e1084e2ebc03986331cee39448b28819018a0e04098515ba07e137426f80730ad647cc8ad8e50a8732064a1bcb2b07222be2a1ad42110a939de4e28c7b1ced50ce59a8607167550c65d78ef5285f50b49c15077a0ee2d1291ad235284a1d3ca17886127c250aaa17d42521a24f3c3928baf0bd2134c28785ff01ea50bc1c08ef518863c1aa17c819138a2fc45a08f47165550b65958445168150ae28c86cea8530cec2228e6b13b63d1c255903719960fbc6728039180948d691a93e1284f18b49e78426a46b4344a12874f08ea4c049b484b70e4a4f3c31b85e91ca6277c6868cdd246a2e6aa12d03f09ba15ac3165423968a10d45ac5421968210d45aa541f84062c5aa0ec6651335504600a8156927f24fc24b53e18cb6266a23acb4515fa2cbc5ac8391086211d291ac6f915f207dc91a85dea79f18b49e6809712714bfe3fc82fc99cf18045c8445b8d36166a1a6d30125fd089e1a6822709a2132c22d8ce721394e6617982ed05a1406e5bb8ab18c0a2b72113c45b069a339c558822709921d42673c4b10ed24d245ea83d10c6a06cc80d4227844e4d9c558834d095e12c422d93e519ce19fc9cc845300321a8c2cd53999832104432f88691081339e1138ab10c6e10bc25b8725267e4cd49e79149174e2ec45da89eb19cd2ac61a684b108b6089c558922127ce0d3455884c9044e48842f484af0962007c00e845b0ad612dc39293e50eaa0c949f09221080a114c32d930128224e6431a83d105a207dc5cd8b130df230844e688190712506e58f940d8c0e2c929f7cd0d19ba4fbaa01cb2707122c3a9f0c2271562196c33293e510ce503422e4ab1869a12c422d8227156230649f093e7852e1da29f0cab108b6089c60c865f0ad6138c3a7834d095e12dc69284110e4a500c17982ed05a207dc9808b9b0df230844e68b7716aa2234989c60115e52ac6113856b09c6116c1a684b1095e4d9c3a784b70e4a2ac486886350cc20f4403b8bfb26254d162cd8018a6270f341e893132386503a989d30128062e6c17682d103ee1be461089cd16aa223457c4ab1869a089c2b584e30a3612dc0d98ab126922f543e0801895634cd49f3434d88b6089c2b5834d0cb617a433292212626504c43193e10e06135c8cf934521aa1154202832305a20f4414982492836126c13d90f502462ac401f541b875e355a9a2c45b044e15ac04c93450122055406485fb1b294f86113834d0ad64c4ca09845b096e1c9433292210c6e467c9f04e0b97422ecc7058bb4a7c34cd49f054138e961d3c26e5313a6260d34a0984d70ead) (ReplayFast.packedGroup 6 0x52dc0a881f5011d52662fd80c8a89752647e482c1064e1b1424b53f794064fdc3b19443297218bc2f7944b297b00549d254b9a7923b841489410a7ef1eb43e1923319f2005c8f5928d200226ac70d83a327ed525634e862f28b606843f187e50da94e7e08081a70e924eb49cf87610ed21f04453924ca91307aca4453cd9ab23c241808a9716762c0c5a38b1b166652f41fa82a188763f5a0d3c2a102021c0c1138725034e1d5c31884d914064f34a5c949510c652ec99b862f0bde05f403b8ee706460ebc24954bb943e09d424b5495a9724cdc657548993b62c029e6d4b92799514607485eea79b4f3400a85ef2936038ca2580770ebe0bbc16853cda98e52ea76fc0e924f1069e0d38a038a7e280a0d3c22702021c0c150874d1dbe525443184d5034e51442fd9489002a526c31580c9299201dc9e680db02fa0ed450f54c98522531618c82d0a913531c4c489bf130626144e59447867629d61c89446834f025c04a94890f9229d424b81a70c5d525634c94af28a353240804edfa8a214fc76f545182021354392874d298a52e4150870329921a1ca4a937b06024eaca28549586c20d9c1db80e701ba01dca4a829127e9532626a94b90a1e1c0c31785ff018e0104a63d24d27e9531643294b4a8d349340fa49fd8a7e27f2a20cb1907322d6a622c30128650a860808703188a18c426c94c52882355c2f794b90d46037c1504ff9a3422d1c5d98bb516322cc4a348ff901663daaa14cb3b28522c92a62d4af09f25302a61c3891ed518c69d684db273e1d843b4949b00e6006c31880970f91311662281010a1e52cca60c69926e952f66ac8e49147a2d1ca5f8bb298d301dc0769278988b4c9c080870318d2136c212932729723114a5e54bf96b6481c59854bda1ee432415054bb81225252634d32710ca040438187250a1e135c3a68475296a52e49ba86a30d0e109415085fb002a526c31580c9030603742148c69058238fa634d3551dea31a4a4b8ff6a6eb18bc9ba85fea973025ca4494b78d4a18baa5ac699285552ce26b874d09aa498c9bed3f306024df2a58d4af0d3a522431754af8a7e1a6c31642a1a7ea493416082a0a7eb1d8c3e393f50f9152b61e094ab832e0502a50c053076609ea15ac7d7056a1f42717cb531c5e2bda801c3c720060f0aa27c81f289d52761fa8b32a92b005c8f5906d19f244cc010892712da481a7fcc81f1ff620bc41883c70782156c22188751ff150766318a08a15f0ec40954c699546287459b8b7916422d2c8578c68a1f7060c87d53cd81c24ea29e4c07102960a8604882a0a76f4d1c1ee93b6a6bb4a1c10350afa9422c821a6d35d15e904061a6941d02024f2404b88a7127214e481f88471916146441f88690d3a42bc3174f6b9ed620629e4c34d283a0404392949d292a52ac42393cd07ba1a1c34d8f17019651140c18539207e01dc85f851b058e0b2c160875323f21eb43e3827b07024f1c40c8e11138e20344118cdb279152aea4a834d283a52a621394a78d3218b2a4ad49d069a50740808751292a134ca52c83f263621a2a51c0c300815256a0e8427292a18b2a50c431169552761a6941d284e1a64a4e4e579cae2d02a4fc3b7149952761a6941d284e0404113872527121384213807300ea18cc0ab801b054a19fc9b4813726021a1c3519411107e211c43483dd090e0bf45d7822927722cac42889ed13d63694489871f1cd62cfaa30c649171d18c60ab924d0b3218c21a6c34d27c2518434e94250c5e14648575461869a1a64a30544ba93614e4a2187630522512aa4dc76105ea1da2a4cd44b0bdd51861a693e10c5a4f34213516787120e7c5654dad967a276c593434da2ce1a94080834d28c21d448b388631b5951ce70587af165a379c5a14e0b967e379c5944dad8d4628fca4a84d3044e12dc3928dad0bde488431282910ed136b63518a3f1c1636b251fc015147d382e038868705221d8c3d682f9291e024406f94731032271c6789497136f2e844db8e0aa92f4d447084a3fa0da371c00b8a3f251946be1489493012136b603b80e901da060c071817d019636b48d091ae9b5b005c6d651af8122510c1778ec9092e07dc92d9355138e336c1ac8b17235e2c3aa4ac99b09c2109c03980750c66394400d91eca92709040fa5485964e52145875491965a2c54a42c38906ad50fe00a906d1b8e005c4c380210ede489a8b3c101069a5184431875121a2134c2878227096e1c94a2086370cce17a491093f10bfe14fc8b3943f07ce0a443b182f9291e024408194852631523e10581f4a90b5214542543f812a041c3e4943ea90b0f9c0eb831705221d8c8d79485138e20649aa83810931459e10b836706ca4ea41ee82c1075a4d543b189c7138a1eb46508c7b22ce52365a28e691769522e0968131075e0762a44c0950f92516aa20c62d0a7e17bc9e69441290f02543e4548599e23284a418e030ede489c59f5167906a20c440f9166a9072d0c7018b14a9030a443b1547f82a2023aa37cb9f259a2e9a1a6c101267e12dc392946f0c6e2ebc5d6834d1b5151be9e7946ea85b50b4429547d842e0d82a3dcb2709fa2cb2a3cc4fd16ad51de18e8492a8eb2eec589547387023b9c92d831d093151c66eb8b0ca8df109c316869925df2ddc5d68baf0c022e349778b92a8db3fb4590546182021d4a9e7d3cf2582)) (q (ReplayFast.packedGroup 6 0x501aa8ec62d2a2e24e4a7e8099048d54669c294eeaa1b04049e0934f044e5434978884708221a64a8b550d8e065434a8a95171f32229ca8c951b8d464d5aa8cc2410d4601aaa8bc62d0c5e157c0a68076aa2b1c9414983d3080a544e99a8bbd1032271463d8baf2a234ee4a798852aa1b4cd4392875709ae1354a8686871f3218cc0a6807705260f4c2028baf2772543e7848e10aa1b1d5c317814d00ee0a4c1e9840510ca50aca0353c1a7820402a85c389139554260a983daaa0f040492f8411108d541640d9503873a3842a80c3dd29ff2e6c5898af91656080c87854fd852607d2131c26305f953ee3438e10a83f507c57e520fa41e2cb2a7cc8610d9d53de5a9843b1651069e0d38b78a72f0a7c1ed534f8202089c9cb934f0ad617a49108997a2a2265c9ea54f588064c32a79d4f3165553863d68e10a69f4e5c2f780ed29c2458c113810101ca4d3c6ab54f388762d52a78c9c518f653b65958d1916a953861138101272e17bca7094ed207e529aa76c5ef01ca03b49a7c4d3269d538607280ed09b24d3e8a88077269e0f4a9cbc101044e4e5c2b5899b133a45441ea815529c14e5e0808227272e45bca7690f322aa501aa77c01726ae3b241758802a9db04041139397294d53ae0348c04a9d34d5c1208a3ea6af4d5c00b54e7903638428c5c4032116462aa72d1550126538e3b0949b0f91538638184d522a24f541e983d50f8a4d3e14b934ea72f157c21391510e060f4c1ea93d502aa1f1414b8293272d536e52b8a97167a2ba459f88e716353a4e7498360a99f0244049808f147d27fe4ff8bb4a93b1ebc391548d95ca36fc5805461a88a4b0449c9401812e4ce26fbd49b140637da4ffcb4717522ecc57f8b5b13fe2cc2092c12516e9069e5d8864917250496a308ba682031c940808703034e0494332899d0a1e1d343a49400a82b03d42ff54018cbe19949be865f0cd63064332856b001e107c43493a906c20e041d580f1018617fc35186a50c4a0054a4d93690d0e533c99e53f79382181c4d54125834e15ac08087030e4a04943a4874b133a17a49fb51a7a34e32e29fbc65b27ee4ea462253f78c6e4fdc18093e9168a271c6508e4ea7ef18dc1b3836507ba0e0440c89c7194211d4995cd5910613b9e65c8d1d1c3504960d3856b0c6e040438182270e4a04944ce87570cce17a4910865b10c64cac1918bff1dce0f7416093ff0eae0c8c3928d591062277c4ec8daf19ba31ec48888191aae0e0424c81c7277650cc9fb8687273d4fdea0085ff1b6e50543b4813727ed500607a8123020609ec0208229048246dc4c88b2a9dcf52ec24983af03ae3b9c04b8d4528014cae99593e9138e27146508c7b1c9e2d145da8ba717622d64a41c7af1c354fa65de8818a6574edc9a883671bc20b049aa8cdd285a277c4f687631b4637963d6948c824b15ac31b87030e4a143c26b874d024a37949f49263265617fc0c280c306c204840784de5a7463794343869906024dec5748b3f16862c0c3d7839d292d37962ff80f523423c1c7bf89c7138a328463d8bf129064e545748b3f1bca2c6a9cace0316322c443d79488a65715ac9d441258a32143c2b586370e4a219499593e9024a17fc0c280c30d0a03c408e86d6a6573c2440c89c719424e8c727cd5910622edc5a38b0321ce2cca092c5190a1e15ac9f485ff275e0d9434283b7024a1b5a318c2331c9d120e5db949d1605069e3188101034e20fc42393950906136485f8c8b265621a2241d4db0e4a4eb426d807309061d2c983862d0d0e535a241c86909061224319944522ca04bc6ab53958c6204040d3883f108e536ca7092c1271218b449c8097272953869d694a699af3c24a65881913a22204a708cd715d153860f58b0515ca10d47bb54dd938a274463d88811cd22ba45a18cd796662c6c21d8f768c6304040d3883f108e536ca6e874b0c6213645018c8b09f2335aa6fc8231eaa41bc42854dd907e211ca6d87030eae1f8c6b78763275a0b0477081831eb1536e28784d50e92322c66bd4c110d1069e08081a719ae53663a58baf288f511c5d154d7a88e2ca457b8e0b072238d2a23cb4115f2511c59554d58d0e1b4a9bac16d08d9335e66b81a726ea0402a16d3b9268e271463d942ca9a72db4a66c607172d4e2e6eb8b10a6eb4e2c9ba54bf87122c4aa5ad2631b2552ce1c08368a6eb4dd484e543d81960d9a9dbcac3147a2d1c5d994bf17694dd638187250e9a2ebc9dc93b7279a52cca1e9375264150f634386a3292e24e41c093b11e0d4f3628c850f0d321b442ff81d122ca18ba9dbc7250e9a2eb443294b5276e3dfc63e93cca76f2194a5a84d7175e4d1c381872526ea1a1c35194cd1c9224e41c089eb276232849db53758a1e1c0c3179375287950ee0e9943aa9a3276c59551d3a3a61b4aa67d3b91c2153363438baf2772525aa65cb4303d62c52063c0c70081531e1808b3a9fcb3f945a354b9968a2cec3248b36a96f2cfc21a8b5299af069c66b544b88762cca9fbce6b16554e7ea39885099af025c49c88a6834f04043818227034e1d2c9cf84d9140652dc9fb94c70ec6510ca5c862f28964e1450194c719ad512e430944aa98f1f0c91991331b8e47ac946944720014fdea5b8101273e069c3a587490e064fdaa5bc101273e13640d3874b0e06531ca2d94b6a98f025412388a70ebe) (ReplayFast.packedGroup 6 0x16dc22d431b8ff60c6c9a253bf83ae19949108fb70ad6089ca0993bf1e6e1d443a9851909920404a62867f2166055431481530bfe533c2cd83e705260904a4754c5a97648829dfd41303ae1994910822709a204049a794bb2a2a4efc85954bba7ce517631490b2a827075c32d92210cce3edc2b5945d1e6e504c25884c927e24f9ca59cb670c0e2e42a3ac28f2689504e7db81d70ad6517491082270e4a04049a7941313e2055431493d927ce0a4ca8083d2a8bb075c32d866524423edc2b582270e061d2c268810128ba18d40aa815327b20a4c0fa9431048e219c04c9518a8bb18a44f84223a48a0a5c641822328630c9c92282d0a85f0b043b45347a48a0f5a7dbd34728623eda9e7cb650c062dd29a3d45d03ae196c33292210bd24f3c26484d128621a1c2b5863728ea1c945d7942f07024d1aa4bcef30722506a9a3d3470eaa085c1b49263286a27ac6508e5308de2d9aa3ac6870e4a2ebc9c6942ea8bb089c0eb944d8c4e42cc9105431a79e075c312949b27614f3e0eb86270ad6089c4f88100a7631a8c3528018a6ef1a6c34e8018a6d72c943248b20a5df0f4c1748492a1ef1c0c26790c7a48a517403b4e7f8642125a133c42d07a5075e0eb84b10c5a075c258801d218e099c31988a726ed39de1ef8b549ca30e445904c43a89239fa152c55b105d099e0eb84b10c66431c00e8e5102ea137c453822704ce310c15288650ea2146426486d925dd0a9600e8e5102ea43dc3a98725054a218ca5d42a58d0e1a6c00c831d0549310e11381d7218e12c426f82670c660074728817500e2229c87b94450d0e007c25b872518864ec43a78baf044239dca59936aa763089c0eb90c70962137c319801d1ca2099c03993cf09c5310e34387252762287c621874f289a0eaca1853b190c21a6c24b83210031310e392875506520a9624883811885099e00f801d096218cc7288071054a05d445390f70e06132ca3a86870e4a19fc3ab86a30032099c5d793b9292e0e049d88bbc84cf0c74248826705f951d626884b10d0e1c943a594a729ae4c1aa33c24505f94fd6584820315dd48fe42384cd247d431e0eb84b109be4fd40eb84b10c660534863923f108d517614794c4a18f075c25884df114e431c31953eb96a2346459350c7829a4fac86393f522a1431e39290c727ea4912863c687218d4fae11383d327d64fd626393f4a89318043018b60a7d74fac03b538da71a2c4a131c28f04c60b429f5c28f27d52f1e5e3940b871a0e4457553f5899a42729c9c28f07a5463e2c585991005431e5d79335177a53c440c4fb78d32501a26fc8a71406526c00c43cf81de17ba0ebc1d702024d3c113872509be0f3ca0583cf27ea075a1e7c2270202075c26f93930d0e4d3c392918f1f6e504c2af916f0c66268c1e7950b0ece1eb43f189bf107e384440d89c29f6f463c113810103ae137c9c98fb7269e1c943aa8519218d4e4e8aa862b272d48c687889caa18f12dc9c9855f24824e4c31583db052e0a743af8077080e060c863945d2765463e26f868703ae04049a782270e4a320c918941300e601d42af916f114e211c4d180911386024ca858819138a31ec96b928d0f5a463a918c4df03ae04049a782270e4a211c918542583a244aa7dbc4df03ae4d3c08082270e4a280c7db874b27de502e9c9855f24824f069c9862b272e1a1c1ed8297053a01dc0c1938528ce4eca9c2c9a3131200844df89c32a161ebca734fb78e06137c0eb8101269e089c3928fb7209e4e14918829f1d7e07d2918c687278245bc45387612462268c4df89c30f5a54129faca0309be040411393efa9c64f0631583d49f6f137c0eb8101044e4e143a493930abe4eb49c9862b07b60a5c7db8076a72718cc1e78768a70b137c0eb8101044e1d5c26a8a0329c618ac9cb8a0307b60a5c14e8d2100ed137e0eb8101044e18b4317925f0abe14fc14b84df28260f4c14b8153184e0b2c9fa44df89be4d3c0eb810124be0a5c31781530c5a14fc11384b70e4a0f4c61384050596431c77d8ec9002d431e4d18987131226149d382032891137e0eb81010e06137c3a5862d0a7e18bc0a9925f052e309c9fa44df8202075c92f8297044e0f4c0eb81010c5a14fc317815324be0a5c3b187c70e064d3ca838c270e4a1014a7e89d313864e9c4e28c7b012226fca05843b1395075e9c293c1218e040411394251f3218cc45381d728ea1d3c26f8847217a0f3c3f187f927f6090417e41d7820250947cc88a72782089ca77938528ea504c03a90c70e9e137c99a934f020250947cc8633029a229c34393c12602089c25b8725079e10b41948baf294e1a8c00b824105fa1eb43f188511c2227b41c0849903ae4fbc0fb939304f551d6863934f020250947cc88a72782089c392950107a63afc51d951aa84b4e1408093c1218e4d3c11384b70e4a5094a8b874f05260f4c202936aa70b0404113934f218e4f049c28f99114e51d434c92f0a8eb1a1c99a8bad28ea4dcc1ee94ef87a60a649fd547593b231ec5d793fda77221429c2d301096e1c94a8b829307a61044202947527f9431e080934f0e064f0400d950d0e961d2402a93851a4a44fc423841108263b84a8b90c701e60ec409a901aa70b1c0c9e0950d0e960404113951d1f3218cc453951f05260f4c20294a70d464e1443394eeaa3f05347cc8ee1294e))) (q (q (ReplayFast.packedGroup 6 0x404392822714c24b6c50f950d137e0554a2e89fd29c614e49d2934903664a329d2d3c122a20f5296dd155053e526429c853f0ec6084c03b87c9029a4d249cb4a1f94c2089c0808a1f0e1a087410a950d25b627f4a7185390c4a454403b914b1a414b6ea86945d24be5394049808f01224c74910853925b61a1250fca61044e1c9450f89fd29c618942a093c1269206cc6e393b3002e00843d794f10e9a4e929e0c9fd29c61504312853927824fba50fca61044e0404392951b139a287c60688091502206c5d387af0e3e08a4a86945d29ca270c29c853f053e54540fa551b844e1c9453081012a1a517438693d9041e3dfa50fca61044e04044e28c7b0e1a5434a2e8a1f138653945d38bb1053e084c29c87af24be01dc429842f2239287e080822714c21c344e28c7b138e3284a86945d29ca287c29c853f053e5456109876324be01dc3e49349223951760aa9503184e18d48cf93490a7214fc03b945d0029287e080950d1346024c04894e5131200843e485390f5e1d8c4298297147610bc92f8077263a09c431b8187030235a450f89d2aa1b150425a87610b2e538aa4cd155053e07d429f876305f21f22530ca61175d43de3a68afe9a3f347c4294a6194c2089c99a90f70d0e4ff44f58ca1044e0404386821b0eae085410e9335020254342f5951502aa431c1af9498aa2b0404a8d90c70c6654548a8551b8202053431580770ae2144c2dc84b521e5543631b862724424c748638da326e143de53081010e1a089c10d8757042a087487b950caa3348842f950f782aa43dc613550daa1a18bc316814d00ee545629a855d008a00fc28f550da1ee18a49ec950589e612d2530ca610e9a0404a8695050e1a083ca89d475184e18bc316814d00ee14d49ec550daa1617ac38682192441542e34c8c42aa0f18bc316814d0a6a01da918d2311345541610c870caa07055461390b307aa18d4910931d030e15843424a618e4a089c5308687266a52f69dc8e11257b2c4c1ce8af894c31c941138263020229840a9870d14760f6a131d3b9266a098a530d2f90e4a040411394bd14760f4c1ed81790b8e01dca8183dd043e07bc51d87570cfe4af400b82fd090e12145305503a44217aa530d33514c22eb29dad31d0da529863928f7f138e328441893b514c152f651d93b9266a0b2c13183d2a5334a64278c4f101254be6080870c9d7f101475f94fca57b16bc29884f525f1298631b86d31721098e217936110a5089e080874b04c6504ca2b8a61251a1a94a099457251a054c113870d043a085431786350a72150403b89f128ba26fa113d41328ae4a340a992bd272e089a95ec42f2699089e3868a3b044e087a530d2bd04c61d243a581010e4a298438682150d4a515ca098019297954061d592b694c3515ca098a6117f61d8c3b487ad0c5653c40d983daa9e31a1c00b906d002a237c40d9503130951760d7945ca57b098c3a48101257a1c3410e94d7a4be51d6910931d188551760c280c8a57b4af413152d3a63a497a95ec7490e960404530941317f61d8c27c85ff25a64af2a2bc7c321f14c7632e931ca82714fc3e087609cff114c73f53bf874e2b829a7c3fb10614c4610e93d484c71d2413194b2a5d32264479831284c7098c973c10122ff196c2f541ed83f20cdc11681ec8a7714ec00c514980ea45fa87bc6350ac24544863c3d507b20bcc15150af83a649227dbcfc900ed36565d38afd16b22cbc9748b168b8f0b2c216431b8b6e11da18bc39125cd098e3a4909c844f0b2c1eb41d78032054c31a4101a77e040421381d70ad63edc18d866b044e3cdc9f84227a77e040421381d70ad613847db831b0c6a30649b38f37044e10449f381530b8e1d4c33f859b00320c5c13145c7a77e040421381d70ad613847db831b0c6a054c60c841126ce3cdc11388410fc651d41e9431b83ae15ac9df81011f6e434433084271e6e4fc40eb856b277e040421384e11f6e4344330807727ce4cd431a815309c64d9c79b8637044e12dc39285ff06361d4c33f91490b36271c00c8819062e098c205924517790c6e31a8ecd003e1c943a7824517360c6c3f18c9b023a265c9888f7e89b739c47f2424380aa42ba080c243020212c47db81d7095e18d40bd94568487504c38193bf1f6e075c2b5822721ee3064335865f08223e9c43490c709b6143c28c94bb0cfe51746ca874d09961c0c9ec824329f9136e9d684db0b8e4f9c257867f0c6a166c0a98018a1ef075c2b5822721ee01dc0a689f0a1ef504c7db81d7044e43dc2878519297619fc9a7945da8ba166a9a7c22703ae43dc26594bb269e3edc2b586371b2a4cd43a684cb0e4a4f645d6829307a60f7492294d7106153161cc8d3aa1ef089c0eb8fb7277e15ac0388685275a136ca09875727ce19fc859815321ee007425794c529cd43de25780710ad6491487b83230032166c36494ef8d96125aa73c7252a25504e38193bf1f6e075c2b58749275a136c00e84af0c6a05ec0a98077298a504c2088fa70fee1f8ca3a9264a98b1c0c9ea915301e204842ff5413a77e075c2b58749275a3edc31a817b0d0a01dc9f3874b0c6e089c3929413298a2eb2a6bc9df19ba4e9aa62cf7f138e328422d4c4795de08cc590445b975e2c4c8738b54863718d40a9831b08b6311c00c541390c20c9c9229345892e124c0e983b488b7) (ReplayFast.packedGroup 6 0x2c6c3d78cbd0466465c25588510dc21c8c2c08dc29c03336c6508dd71c02313a55ec5790eae517413185fb0e4a2af48d093511cf2271c4e28ca118f63eb483b8445165a2ca458087af07d6375c70188510eda18dc343950d0e1a18b431781f7041e086429c9231029601da7d6c9c518f6214c7e68fad138e328466e83eb1bae1db471f4abd84c6468455e8b1aa3330c3c3eb4abd8af21c941318b03071220644e38cdb26a22cfc5a187af1c221a1c3ab945d0bf62af459b91990e1a3ee43c5922114c252663e285f2a33307dc10c835924423e1255ec263167e15e45a187af26a21c9458183891032271463d8bf109562d148cb89cd1c4e271c6508e11152e295ca2e860f23321db47168abd12fd46662bc8725071220644e38cdb0eae098c2fd950d23321c340fb820f04e60d646e0898301962b340818130a8bb098c2bc939b0e4a17ec3a68b411cf24fee9dc89c518f6534273cc81914ca181c30188e10bd6196c72fcb0d07122c92532cb0707122c7a470ce79161115e613185fb0e4a1d2c3a485790f0229945a38aff16da397c38681f7043a08548f685390a8201dc4df814b01c2032407a8ba916620cec1198391020623840248ae29cbf2ed45a3874b0f0217ec58c833507d61c3457f8b19073a1c940fb8e5ea793470c5714a658bf629942bc87810e1a087413182150e921d2c39293c8a7970cec9f153c9a3da14e403b941d27922bbc3018aeca79347b429c93c907023bd41c883a3256e2c729e4d1ed0a7201dc2a081f727964fec9e4541d81da5462a0cc14b0c5d4f268f6853900ee15049a88ea513da214c42a87ad0d0e1d8c9e494750c5d4fee03b8e71088a498c58f89cb01c20d8c1d593ef8c162b2a9e5cb35167e2ba44c18b1b0f4e052c0708233103203244e68cb70206096c0248acc9ecf05c47b34e3f922a27b41e08853050e38fa532c2630af21e043a585fb0e4a29929e0c3eb066a0f029d9c60b15c14e963058adaa69b182c56452a78c162b3231dc2310c7529969a88f7f138a31ec53292a7167d2996532932590a6276c573839b16014a9e8d08f071efe271c66d941d138a2fc44e68c0d14ae2a5c5748b03163608cc818837b08964a9c532c7ad14c94a9e708871f20a61c8c7ba86e110de02c47cf52998cb6458a8c5c7c50c5d3a462a48076977f2c7c30192a68f4f2ba41c88b1a8bf71bfc0804579a9b2098e113870104c61e2c8618579029a45449d7919e8af3089c13190c30f1a1e2c2fd86ff0f4e1d340a6815f0eda1c947bf89c7139a27146508cdb1c4e31ec748911d177e462c5618a3d15062ed457f8b5b269a2c645988bb3061a0fd46ee8da7087210dc3e981ff0af2154c602511da48a467a748cf7f138e328431b81870cce4c744318bbf25324d342178e91223a0ba419652999efe271c6508da926e12efe5df8da9165e365421d8b588f4f053439287a7248a51d48cfc6330eba0f623d3c76d177a1e9c8cf925f0bd64cf28cfc76d177a1e9c40c89c518f6462e864868724bd43266158a8110362e9c5978b590f5e47c2615c85510a2483c3d794f68f4f20644e38ca10c6e4c743d38bbf976a2d6c86d8b188f4f20644e38ca11b522e9c5b58bb1172a1ebc8cf426384c617ec11387010dfe1c94864874d177e30ac3d380730ac615bc8b785eb231530ae20182c3260a45dc22a8453048e53f494c4bbfa66a1db499287a70ac615bc5d68baf277218b434394ed1c2227ac6158bbea64b4cd403a91d908160b0c1c083d3085e2ebc40c928398fa1fba864c2630bf6089c38086ff0eae43243d385630ade17aca85862ca19326e403a807123b2102c16193d5075a45dc1e983d901e2054c22e80990b86432431385eaa19321949418d568fdf4ee44294263844e43243f787250bf61d3499a8baf04c64c143d385630ade18b434394bca60b101416183d2a193089c37f909d219217aa8cfc5a92161432632d94b28fdf539c2fdc2270e021db439287810e961d243cb87950f461fac3f7814d0bf649148cf90c917ce431c472845327f54326922814d1d2206cc229909d244218cc86480190a89467e922814d0c5e4cd431b818109360e049e588189d23124c24b81cd076917ee39285fb27aa03b484e45fb8eda4cd478488190bf6271c5da8b5b163232845f04c618c922e5a530d2210c5d0f3619082fc866336bc88f42278202089c198870d25b60f344dd950d14c23064827841300ee14e48b794e494c30b2c8cf94bb209d26ee3a587e309e328ec3b143cd9d2220fa198c22702021c3496d81f7079a1c94198820f0432306441f92f1108e0f74209807709e248c434c8c2689e3541c29a86c318c10cc611381010e1a4b6c1e6867f0e4a1d5c51d84f1042607bc60c883f25e2211c42f83dd08263c241988077103216e44e88571110214c49d2842f16aa2eac7bb8af889e31c3496d8a3b043e0b2c4238fa722ee197c43489bb1476087c165917709e227f422a8453003117ee78494f328310f365d7874b0202089c38692db147644fc692874900aa1c94530801b042607bc60c883f108e1fdc3f187f907ba104c03b85710a624e9421783cd0c5e1a1c2fd83b10bd64c949829354a74b0f6c17e8153002d298611381010e1a298496dc371043a3062530c101044e1c3489f87490e96087c1658847143f199462149fd843e0b2c51d83d2844f)) (q (ReplayFast.packedGroup 6 0x27dc1f98468a457080c1ce8819138e33c437c84bd139a303465b90dd19b640bc82994bb101a3d2c633d22b18ce0d62a5dc39d1032273460690530e3a1c7c4e28c7b138e38444298581033e3dd47b18fe700d945ce33285f3108e032c8b9545d90b62122a23c1a1285b05d40ea51d9975a089c39291d8a82f196c89a53fb9032271463d89cd181a384438e89bd1eea127c49b84c4a7df3ab444888f911120c4c12f860900994c8630793b70f5a4c829dbc8610b7e1a647e49325a63a1b3a990c819138a31ec4e68c0d1c221c744de8581033e2ffa8eccaf916260e7440c89cd181a271c6788b9b260240bc3bd8ba3146229dc55b94ff1656505c1fe8dbf089a330e3dc8cc29ce33e141ae4d4b992616fc32d913524921fac0d081750202075428f81270bd9335e2f2835c989f13cc0224c2da52e3e34569470180ea47622bcc86128ea1b4c36781d10b7a01da131c3a3074a2b1a113c70104c617ec2bc8d4b10be313c3c482270e1a26ec9bd8219041e30648f68539263515e63808ba904c617ec5ad85791766313c3c482270e1a2d1c0fb89bb1632486c6168d72989f1c045d74a3381ca17ca2bcc70104c617ec3a587930af2089c9bd8c4f175d26ee99093248e0317ec13187010f121c344dd8a3319ae083c10c91ed183214e4827883f263621a429c807702f230646574cd78bf6098c38087890e1a26ec519872519ae39c420c9325843a30648274e7189821e2451d87690a724c6c332937c99af1e2473883dd19ae4c861658789042a42fc29c91ec9f4f087460c88469ebf2cdc70d8b4a9c472eac5c88f5f0fa1065619d939d1b0e065405c8bde8e0326ec51982630bf61c9471187010e9a086c9928cab0f3e1084a0e8fa72642217c6215321a77241d44f68cdd26414c9610d870c9ce3211c7d3865f10d11c0671189bb1466098c2fd87251ce232ac3808421264a2d049fd8818a64b0e04a5d8ef4a64320649aa8381297539c69dc9321108e0f7420c94dd168241d473889f311024c94a058818a64b2cb45738f7716394c8660c8ff9843a1c32711c9bb277228cc13185fb0e4a3fe43a6932519561e7c33593211a96217c7118e570d0e310c2f9817714c14e565a189db16594c9613189bb14663fe43a693b90e4a287c41f932110be17ec2f5874d18854c865de8e3520eb39a45a04a1f8cbe287a7fcd3b926d21c947bf8b41138a31ec9924a339376098c113878919561e74380814d0cd6104c7d38a3322a632fc771847926b221a422e8d4d8d3a18ba519c263044e32ac335814d13761e243b685fb0e4a28cc3a693b91a9a2eac5b38b1316560e2485885a9195e301a6a6cd4d1c4727b4700ccdd1cf1353671193fc9467098c1138cab0cd605344dd87890e4a3c1c9dc8f7f139a3034519880918af2be45958dbf174528ce9dc8e231c2126ee13185fb0f26089c4dd8a33189f1c3410e8215183247b48278539217d28ce1318793044e1d2ca2349bb84c615e43c982270e9617ec99087930e1a26ec41f8fa7059630622bcc7930cbe315a131c57914662ed41318b470bf61c949db8c4f175e2af458c9391277638044e34c4f84c628cc5a38b3106761c942bc93b7176a207c5d98ba9150628f4561860f0eae2bfc5d78391103240c44e38443088232847fd8c4f1a9a1ec444c9069228a2e5c83a8b7d1f9f194c3288d709a9b2ea41198391168e0cec3928819138a2fc41bd89cd181a271c6508bb3197a3adc39186e109ca03d45d98b47150628f45618dc3172e41a443680f715c60eac6a64dc38d3217fa627cbb3168e2ed45988aff072220644e38ca11ff6271463d891319b62ea419d9031088228f45618b19272a0fac6eb8c4f12e61dd40fc8fcf1ff12af61d48abc9a9b17eca2e4abd843635343864a33957a098c9a885790bf61c9451984fb0e9a4fbc6e1942d10320e0477a94bd15ce0e8ca2e8b1ca97b17ec39288190702502ca2ed45d0e021e2c8a6545d8e1a517410e82150a7e47b2a5dc0e706d1517638694e3043a14e495b542da6a24fbc4e28c7b285a2e9c5d88f23165d50b64e28c7b285a51cc2c2884f28ba2cb4a44c7af165151763d689c517e231ec4e3891319420cec81b945d0eda430c3c68da902be5074a4487af0f6e2bdc5ba83910ca212ac7b0548995f64f8c5d2545d867627145f889c712263374a86870d0ec61d8471f821d042a0a1c7a9853907ba0f240488077026e0384064836301ea0e047a3542d938a31ec4e68c0d1c4e271c65089db10a621445738a53141a2a4c5968b29088e3f14829942d1d5e36a43e88e2d07de154c79a542d96522cb45498a0d14a61db43ba950d0e1a087410a91ed139614e4057807702be22446e488730dc21c726e1cb45167e2d0c5748b1b0f4e1ebc65e8819102227344e28c0d18f62fc46e153ef96824feca1c4bff8c0225fa519cabd04c64d442bc85fb0e4a1d5c10d8a331f721c34861941d24622ffc8c5cb6b0c062dea5ffc21b1f721c345ff8819070235325ffc78b0eda271c4e28ca118f636a48c68637231651cc5ff906ea31721447348bff8d0e462c5ff5231966a180c59b4a3394662eb45a093b9285a20641c08fad13b627ac6508eaf07ba0d827d6cb1f177e4fba55ec26326a215e43928abd09f61d349d194cb23423c1c7bf89cd138a303463d8bf11b8607ac7e694889b87295c54b8b3f15d2) (q (ReplayFast.packedGroup 6 0x26843aa803115de2bf49898aef0d0e16fca998605158e2b9c8e1940aaa6716fc3548a8b1496281436d86870f9a1c943078819138e27146788c7b1b8a5474a968aeb276a1eb465accb5137954b640c89c518f62734606806913a222044e38c671942206c8d19173196a3ab46018ccb11f22f6c188819308d545ce3bd83f71d5d00c6392803122e654b440c517380620dfc113875522e654b61c8946ca2e71f34a9693712a62271c6788fbd0e4a273460695290db6546c65b84fb22e62dc4346868f1132221447983130c120134623825ca2e7206c39289cd181a54a436d951b138a2fc463d860f0c0245caa96d3712a5a54c6551952f8c022aaaa96c9c719e23ef4633881b0e4a273460695290db6546c63689c517e231ec650860f2a4a2dc48b9ccb5199645cc592552590361a343478bdb1806548632783f9106100c61bf8687044e26843aa87250b7e00c4446881907220e9c58e8861068a197436743458b7e21849da91c30dae1f043e181cb131500c611387550b7e0dfc36d868713421c944e389cd19e232dc6068dc500620d1ca8e9521068a54ac5ac952707465492a95c725276a1eb46df8b2eaa5308c43dd8a90aa4f10bca11915107a6320c1ea829704421f141b355258db61a1ca5ed4bd165d27d64e88881138e33c44fa55238ab61bd2990c60515c10d162df951d0e4a0d1499055218b7e547c1d183a71536470c543551f8146027c392922b84ba08cc5494345938e319c4e28c7b0e4a2734606806910361b6ca8d86a90d0e183c65a885319961eb44bf89f7276a0d141d1839116390d1634389c70e4a1b6c4e68c0d2a36274444089c517e2183c8b9834524554ed62df8861276a1e1c7e453b580ee07449da53b7852e01da915c687276e2c721a2ccf11f7a1c9436d951b18da328427d91a308d611a46018d7107ca25049158e3712b20d14057800909da1c8412686f70eda2c6c96982971f8e2fec4e5551d8f0a14e432e8570a643271463d89cd181a01a42df86a90db61a1c30793212a1a0e8c1d38b4b23862b4a6f8c9d11102271c65083f91be220c2a86c687297a2c82990caa30db62734606951b109e4c82633cca119e21de491385571b5100c639286db139a3034a8d89c719e231b465b86870f9a3f840188b1716f6319c10087ad276e2d62018c7250db62734606951b00625432a8dc03d00761c82018c81b138a31ec30786a9196a214c3d68ccb139a30340348bf10d0e4edc7849173006101b636d89c719e247647de8c6d139a303465082031c3a1be46018d71112212f44a0922b1c6e01b44394031938a31ec4e68c0d00d2206c4e38cf118da337436d8031163a28bc58055198c0a2b2265ac6db138a31ec4e68c0d00d2213c0cf8a910e3a00ec65a4fe1951e0e747f0550d938a31ec39289cd181a01a440d89c719e231b46508cdd0db61a1c27d8b0914c64fd4551839d01361be49fd87ad109e28bc9db8b4a86ff1a1c11389a10eaa1c945cc8af524de27145f8837f2a1a2cf46928b510c622c9aa86c78329e20a5c2088bfb22ee261c641941328ae0f640d58016a9e3306492f54e78cbe537642d89e686ff1c9493789c518f60dfc5cf526fa4de20621bfcb730e4a27344e28c0d17e253749a0881b29e2183c1bf94e72a1953c63dd94f110a5539e2c294e686ff204440d819f033a214c38b837f164d54363548a6f155e25faa6ecb7326821a1c2df94dd07460e9c5a891c315b153763078725155e29bc35494dd2a19545629c8570a3070c1c8c1550d8d0e52f459354ff8c0a2b62a6ec9cd181a5372a78c44b164d38761fe8e1ca9cf16049308722a9cb067c4bf53b790c216fc9db86cf0f0e4c72a6ec84f033e1c7c38e8231196950e6427843d2643067c38e8cb58b0225fa4d0c2270eaa1c9498089a1173650e465a94dd15f21c9499054dd938e33c46e28bcd15ba45fc3048b909b8b1c9425b8dc50201339e60185ad0c9e06ec35d4cb595f22e8c5cd930116ee537465a8ce699ef0afc67b54dda642271463d8b77266a2eb442a842f10a21eec6858a3114ee2adc4e38cf119423ef48ec94d916aa18045c8886129ba0e041d38add03a644ac24a865d24c5537655b8a771462342c42a88510f7632846788fbd23b253645aa80318d3200c2a6cd1a3141550e65d18227260250e2a68c5eb0fd604024fad17d13e952ee1d19172a8731c94a5d9438a6434c8440c54bb95f24c8434389cd181a2be4a5d8af90e4a2caca5ec9c517e2273460682330e420df4a0ac4e5282952ee392884f1b7e2caa990c391165500c643085bf19424c843b680310d9d48ae005822d09da1c828ecc4c30ef21bd28b9c23306fa06745ff4cb58cbe216c65a50dd90320e445944d6d8b02129c2764c9b90c226960e98c9a9343089c98087cd0e4a47644148ab714ee28c45cd8ba316262be48178203073a1db440c8101138e33c466d86f922e615645bb84bd04022d5442e89a1054e3e4460c8b41081221224d0c39d0efe26844d28ead01aa41146b6835898cf080c1ce8819138e33c437c84bd139a303465b90dd19b640bc82994bb101a48a4633420184060e7440c89c719e21be425e902f0ab227346068cb721ba274444089c518f6336c91587b9040210fc8be94bd0efe20344d2889f1d5908061ce889913421dfc02f922906720802a5ed17d0efe26844d288991d5a) (ReplayFast.packedGroup 6 0x335e922868719ae0d1492f8327052e3f1c9654345a48a0d124fac725139a3034a9486db2a36271c6788c6d194204041138755134200c4343806d13ea2d645a78a9b1f7a319c346868f17b6300c6a08b05179a29b63048ace93eb04041138755134200c4343806d0e4a4b7c4fa843514d927d61d186db139a3034a8d89c719e231b44e8888119ba214c4fa87ad2a624fec1809329145e2c0a9fdc687179a52ec31b93faaa630284051846aa97718bc8c48a330be6516c99653fb939a3034a9486db2a36271c6788c6d263232846338cb92a4a2cea96fc3a313a222044e68cb71342089c39292df0142028c7f0846b22a24c4e2179548a5bf0e8c39289cd181a54a436d951b138e33c46368ca119ba089c3aa89a100621a1c03685d509f6352c217884f087655248a88b2f1f7a319c9fd9525201a080c5864d4b82022684018868710a61eb466b8d4b2312309c92f8fc7134628bc4e14d4ba39a488266bd1510bd60d16910829725be1d9a036c65b192644d492494af23121fac3f1886102ea06840808d4b03aa510c2f680df008900c64d082270eaa00c40368af717322dd41a294e72a6d0d165ba83450b7654d4a9b4345974e2dd466b8b532a6e0d145ba4cd79036118444689c518f653dc42a420199ae1be2036c031044e26843aa806d04022dcca739340a4df490404e500186022cf2100d4e7040254f250dc01520010806a738783020249bc41487cd0e4a0804406882314362a8c50e8b3726262c249fa953b276b1b6c81783a3111a271c6788cdb06aa3d2c80683f30ab23e0a989c783217e27ec41e8c190fc60a5c96f9224a5ab15d438e420184024b54a9d52df8c520f6296ac88d138a31ecaa24201aa721b6c44689c7139a27146788c0d18f631b4a8d9531040149be3c185390b7619a42b8420190aa1b6c3c188290f9a0804a5d4fb7aa92497496f49fba17e211a036c031044e26843aa806d16e62e7c9a0881b15ea1c944fd8fb7138a49ba7dbcb5110c216fca9a8c7b1f6d27ee40d8461074620644e28c7b27d501b6018822713421d540368aef15fa4c4c57787250b7e54d44fd8aeb068b181434c834493f72bbc5458a4b140a11844fd940b15cd27ee40d88191c22271c4e287b90f76328463d917306fe2152036d3b52a6227ec9da8031134201b45bd8b4b1ca24b52aa3c81b138e27146788ca118ce31ec7de90152a87342c79a8854a5ab206c3928e110f5a4b545318a1d16e2206c70887b91032271c6508c6719e23ef44e28c7b10aa550459b842f2a3e2c246a08cc3089a2c82aa0d0151e6901b69da806d10364dc2818d51f085e40c2036d3b500da0e447f6552ba48a0a741e9406d8e4a00c470887ad134201b496ac07325a94dbe062836680db1c94113875509f600c49da89fb284a206470887b913424dbc4e28c7b10aa10bc36d89cd181a546c4e38cf118da32846338fbd00da1804586951f16763cd43299064a84b18045a749fba76a1b6c018822713421d5427d87cd0e4a22344e389cd138a273c6788ca1181a31ec4c08c6d2a3654a4a9889fb16f62dc440d917318ce342c42a843f17b622644a78ce693f727ec50dc6011a2927ee2308867111a0e8c3e68e1114361eb403a87850a7216ec4fd880305d21d9a9dac22713421d549da83a307220e9c34c952a9f6f21443d68fb70cc25092a95c5bf2a6a0d1458e53b58d324ed27dbc2771f6d547e931954717cd53863e1832108a646ac24b4a1b88c21b6c4e68c0d2a36271c6788c6d138a31ec42a95411f7a286a9dac2270e4a20644e68cb713421d542df95350062547caa1952b16f62d2c40d94e1276954ae39286db1032273460685bf2a6a553440d952b16b1553639288190b7e54d470887ad276a2d644e28c7b10aa10bc68587250db62734606951b0b7e54d427d806d1c922c14aa5d1512a930f54aa3c3d3029a4edaaa1c7251032271463d954316f6206caa2cd191641550e23087250db620644e68c0d2a36271c6788c6d0b7e54d43e695431f7a286c4fa55438e4a206423089cd181a1b6ca8d89c719e231b42df95350f9a5504406881b04022c5ca939031a0622cbaaa0c461139a3034a9486db2a36271c6788c6d138a31ec685885506fe286ea938201162d0dfe6508c6729b100c64d0837f0062539c50d953faa6e2dd250dd4e7143654f69898aeeaa1b0c448854a1b8e4a543450d8818aa1b0e8c1c88d251639286e3928a1b2a1a54ee6928b4aaa1b5434a97c43b1641543636d950c9437539ca978a1aaa731804a9c54bb8c0252ec5864a1ba9ce1e0c3e68601143654e66928b4e94371c943008d15139a303436d951b138e33c463688290402286c5864d159046345250dc6012976271463d8ccb143552ee217843516760dc492e8c1894371c9430089cd181a54a436d951b138a2fc430794bb164900c61bf822713421d54392803115ee2dd45d390dd143654de3008b8eaa673f7c4de82d905c6096250dc68714362d4c1d195329437271463d89c7194216fca9a881b10c24ed43d687e70f821f0c4de8dc7085e072c24b8a1b0da954d63c281012a3954ce4e28bf118f6271c6508cf10d52206c5ba8a2d14e62acc3e687250c1e11848d19173165253dc4de8ccb2a6a02046728695102254cc4bc5535938a2fc463d89c719e2206c4bf87bd095626a44089533a3b2300a018c37f044e))))) (q (q (q (ReplayFast.packedGroup 6 0x268c01a892712da270c4e989d5073254b266bd15125a62f5e14b821705a126868a8919e92d30554a818cb307b61a9414e80148efb455464186af8a7249121d0c1cb0dad0d1640d89df145e088e21e94d880db3ef45eb91728063089c3aa8725134200c4661806d15ea088c3b687830f0e09dc5cf92211fc2206c587839d1032271c6508be11bae2d448188b3c844701b41138755134200c466182230cca539c4fd926f2001088e080822700da2bd45cc8a6f155e00c42ea89a10eaa1f343928b9f25ce206c5c68ce7161e0c041ce8b3d1032271c4e289d11942336c63d88811a82088c70883451a1621543dd8b51087e2f6c5f083f521ce22b44b4864d0efa07fc1838f4b06ba0e847184223844e1c940368af519ce2c3c1ce8819138a31ec4d0803125ce0c0459e8b9f02021d5466186870d5e335c3d689bd085e088c6a5d22124bd1abe113872500da2bd46738b0f073a20644e88881138a31ec4e38ca119ba268401892e706022cf45c68b9f103629bc5578a290eaa330c5a88d4b17c2439c21e86af0c9a2ae4a924ce780da089c01892e702022f345424c2f852a33124fac5412a0901b64d0803100da19943c180ad820217aa036c2270eaa26840188cc30f9a1c9403680ad0eda1e1c3f587ed04ee48846738fe1060227d457b8ba716222cfc1ce89f920622d4a4fac2270eaa3f8418092210eda1c9436d90dd206227d49d38c2f1b894376581902f15d140c60a6911c9fc34884738c0ed0bdd339e36c817d1e2d02b603682270eaa2684018872502024b9c6738af7174e206c7f0830116222cfc101839d1032271c4e28ca119b631ec42a8345085e2d4c05683f51ce13f865c78101179a3d0e3048ada99cf268401892e7020201b4113875519861f3439286db13ea1184673880d26a2208c40d8a39157e2bf47a18b17283e0e748178819138e33c466d900d24520d641aa855902de11627a1cbcd277e40c2673c725044e1f343aa89a10062330c036810125ce27d46738af31e860c045749361068b21443d683449e872f343048ac699cf1c9411387cd0eaa26840188cc300da04049738ce71efe0c043e68cc313ea118427d89cd138a32dc63d8fe110a221543d6842f262e0d148c28b0326520e744e68c0d2a521b6ca8d89c719e231b465b8ca118ce3ef486e8d4102163ab47a18890868b330c1a285eaa62f2cec989d2452a91339e392810113ea2f346738ef51031339e36d8725138e27346788c0d18da546c98c89c518f62154217951f19ce52f486ed54727f5339e217951f1b162cea4fac9f519ce28145258a8b15fa2bcc5758609158e2f349d38f092a1e2b944e38cdd0f721eec5178ca118ce10fc8b98f339a823012673c9f50db613ec79993a71e12543c4e389cd138a273c3dc87bb19e2328465b8c0d18f626046368fe12a36339c5a78b0516b2080c6a0809b11de4fba7a1c8f9111201347a14ce790aa346421f8bdb1132253c5978cdb194233c46338fbd1806339c1fc8b0d1062080c0b8835c9e6727d45e68f33111a29b65368b4e9e671b6c4e389cd138a33c46508c0d18f631b4a8d8d0b10aa10bca93954b18ce3ef47998b4f153655045994f339e664fec59d49f5901a206c68a8a39157e2bf45ac82e5162e507c9da42e5979a4c5a056c637244220c414b8ece80db089c3aa89a10062330c34389f50e4a089c3aa89a10062330c0568af721ba27145f88c7b138e3284343806d171e1a3c3468ba7103628b45398ab302024c4ca148b3f060240545e68a7d0bd62b6c03b8637074e0a9c41687791ec23cd442982e51e022ca2a14c1011986335c3d687c10f8626f46e3842f02a627c42f55313844e1d544d08031198602b45d3881b0d0e01b45c78af716a60e8c9898b3f296e0f947eb5313844e1d544d08031198602b45d3872515ee43745a983a3138a31ec66e881b145a29cc55994f71a95330e3c285390b76134c3318570815b26840188687015a27d63c3922114c21f142f740ad844e26840188687020227d49a8881b10962bf40568b5919ae1f043e1906d08aa054ca8f822314c102b60568b2e93eb04041138755134200c4343806d0e4a27d46618afd15e64c4c347868d1516292c50289c7139a27146508c67181a31ec0348bdb010e2274492894328522ba480a8c0314fa0a9c03b542998f6118436d84fb0772335c3d68a9110a61c742278d6d06de2332989ca8b1496281457592df0c124e9c5e68ac6a5bf271c4e689c51942319c6068c7b22e601a4a9249f5820200c439289f513da3374661c81925be3dfa4fac101044e1d544d080310d0e01b439289f5111a20641c08391073a2c7466191b125bf2f3477a4cc38202491466b87ad0fc61f9c429842f092527d608086db044e1d544d080310d0e01b4392860f138e27346788ca1181a31b4a8d952913ea118496f8cc3109e1c746df8b2f1f7a319c5498581033e021c492844f2a8225fa661c6db139a3034a8d89c719e231b465b8ca110a64c4c18093291fc22c0c59d8fbd1a821a3c661531390a61eb44e68c0d2a521b6ca8d89c719e231b44e28bf10d0e2f34a5d863724420a9ca149313155652f63048a86a8532f343438ae1074e52f2989cccb12263284633883128522b5c1d39312a8531a3c5ed8c03202a4fee3048acca6272cec1f78c0317b60664a1452dfa48a335c3d6931310a5) (ReplayFast.packedGroup 6 0x1d3c6218fad1a764d4401a822700621d3c39292e709c642242bc8855085e4c943018b371eaa2d2a844c6db00e21e1c1928217211227b46d28cdd185a180c34c8ce716424dbc9eb820b082a2d2a844d35110aa10bc91992311eaa4222919c32524653eb636d8d3b26a200d411380310e9e1c9459a92a51f5a4b9c27193370af327b466e86990af14cde7aa8855169210bc992c329075221849318492a5cf16f4a9a52a5a8922d727d6c07509c60c943c38071166a4a944f68da519ba30b46738699042e3eb49b793d7041610545a452a5864a3d5442a8b49085e48ce1d4841510c2124a69dc0310e9e462c40d80310e9e542c01880ef006a34ec4e28c7b10a221543d6842f2a9601cc96b4f3781be4a9272fc64d0ef236a25ebd1651b6e17fa3d4ca9105c6214a077c78717ad00d61138035173600d45d68e5f006a089c01880ef1e6e48842f581010ada1ea279bc22726021a1c018874f00ea01c4919810122263cdc6e2903f0eda007c61089e11b5218dc9de93f0a4671c943a781571cf1443e0e4933882af45fc0ab45ed881651f2077d3352602271c6788dc50e9e1c9407789c719422d042f68f338ef60fb475745ed8e4a271463d89cd181a271c6508ab714ee28c45d18b4118ce01a48bf8b910d1a1a3c80a8c0481df271463d89cd181a271c65086870c1e2adc53b8a311746319c03480ef24422984316814d00ee15747998b1311de17b45188a77156e271c65085d50d0e1aa497394f916a93cce88785f281df48cc15389c518f6273460689c719422adc53b8a3117462c4c633806901de17b65c8868d0d1e3cca077cb13146229dc55b832500e20a9c2ea86870c1e1aa432d92e7184e2d542028861206203bc2f6523380ea085c9ea910f81d63d5c5b345799032310c2bc8bbd1f5a4f5c800d0891691397e01a936d006134ee3a787251032310c616857928ea529c92495131b6e2ef410685ff023a37823f6c60316cd0716171858129c900d601a82770f0e1fb43f58687044e00c43a781c5244229843168cd782ee40fc2f941c58d0e4c946214035806a040434381c513a74884530862d0a725262493d413124e005a0e2c0310e9e00d462181010d0e335c98e807728321a1c98e91890202335c03b874f2002274ca099443038a4922493c7c3288509c64308cb0806b09c4343822700621d3c01a8b63271e1d3c5b181511a7500d6138868700621d3c01a8151124e4ffa673c541096a367474c4927806a04042f5868704e200d40a882a726a200c43a787250c6e249c5df89c7139a27146508c0d18f64cac6d487791c021a343478ce71c060fbc5888a8f1412293ca754ce79422339a700cb3b1c062c32673cb0314ae2a5c1e78b3e977f206453289898c0e397a493c15102021d3c0abcbcd1aad054603a865b19264624a4a9336806b00c43a78c43006200d43a7918a806b2efc1388031006a01c434381570c5e52bc0a889272821055e34391890d520c9403887cd0e4a183c4c4886102ae3f1ca0987e50f861b540e5801682af023c0ab862e9313092c212820b19ce26224b6cb0712a7180c584420b84160a5416840358d0e462435483250f9a1c94307821712a625b401a8fc713a71f8c3f286ce92a7085c192807100ea0ea4430926326c240c4a64836912a603c24b6c62f295e054400a8927a466520201ac24b007e274c4c489d5006a25b44938043221e54b25dfc10104e200c43a787250c6e2efc8c58e010c6e0c943a78e4f265621841ee903118594fbe0e586cb24664d0a818c3af03a6126a5dfc10104e21a1c018874f042e40c44ec8c7b246230b45df89db0f5a3f1c9b793bf8a82290a9b7d3d901ba3782818c0310e9e09c49a8918b042e0c9403886871b4640c416885410522504c6b786351d3200643f281a10dad40c610b832526a21a1c6d182d1052a0a44818936f0c6a14fc6db8015020e17fa9dacb3f19722d4a9b0c861039632c2818c983011e024c01f8043197209ec1d48cf884e31a1c018874f04e21e1ca6b42718d0e089c018874f04e22d8c9b0938f1a9601d48cf865b292a309ca579031130d4d86113827100624c5e3a7911d96c634ee3018b72938714e48aa49a38a7209d60c2807684e300c43a7827504e2268c5b28607171d268e3438d4b17ae0a5c03a89a304163f1ca4794312239268e3438d4b17ae0c9414b8075233e4fdc0aa950322ee18d420282cb0a7e219c2e092912376037c12494a0879f3504a7542718baa1a1c8cf87250c1e1aa432d8c93295e309c92f814d02a60a9c5eb9031131200d449389a312da270c13889d3073234ec97342718cb62f5c19282970202335c4308405286209c424d81d3079d4b9e40d86db13920e646b48779103225bc4e68df1181a50e213ac0310e9e09d4621526f885e0f6a8ddd503237600528e7ce310a721da28cfc5412826515c0eb51858f5a26f2718d1cf00ed09d6018874f279e040434380310e9e1c9413a8e3125a540064d5860313a938c666b86a90d0e092c3e6860f052e0c945fd8e312002309c673820b1f8e07d488ec7ad21bb08a45de92cca063515c00b5001852e2fec31b90009c6349147188268a003462c40d900116962c24a628d68a00338c41ee88311c0338044ef4e3185a245dc1058603135509d6080827519af16f4a8e427599ae09b413a915297af102c1928bd699cf)) (q (ReplayFast.packedGroup 6 0x22a643091350ea9010e0188b7d0fce2d1c5da8d59044e2e845d486db0e4a010c58c83eb066a3bfc48a404380622df40218ff6884b38dc957886c808700c43f3803310c2197498e9263064e10943a7903100a6010c5d74425806600c45be82270eaa16fc21247e7806200cc3f388a9175d2f2e1cf8ae29153309c8d59189248a26fc3c289c28fcf00c401987e716fa48845d784050f0e0a5c8cf88a907b11f9e01880330fce101498e8ff6922b2bfc3fbc74f25411f9e0188ff721122eba212c605279100ce018822717422ea436d8033084a1f9c48a8b4707ba1c943fb8b1928820cd464788191ed62bfc4e380cb19e237142f9874f1467462c5b647f7806600c448a87f7175d274e25e85db12b20d0c1a0886c922b199432f93068fcf1094019803124821e64209841123ee306461389bf13862eba212c033084a1f9c42187eb108d1f9e0188665260d109642d8d9682a30a4c1089264806700c45ad822717422ea45da8e7913be05441ee8baf006635649939233084a4cac41786370eda46243168101297617cc51987ad0ebe03ac1af89bf15c607d41d28229259900ce1ee8baf0fce352c3c382cb058e102c8cf8b19288200cc3928819138e336c5da8baf1a961e1c8cf80750c6e196c4188867101a3dac1aa80cb04062bfc3a788a90c6a14fc2e088030f5a1f0c966928d237608a4a7e808e915318a40aa9465137d1f9e5da83dd175e2df43f388a90eda0b3c41a92d318c122a65d791890067309c4df8033124d1f9e5da83dd175e18dc0c3883104ee467c3f391510ac245545e589be8fcf20343928b19288220644e38cdb0c060d545b682030e9e2bfa0a8ce7913be24b448a8031176a2d6c1138ba1147a2b0c392913b239235645a383e5231a1db45d787790ef648cc2ea862f026e05445cb90151ae2224460188e9115e23d43f38b192882323c19a8f6b253e22a480147e78c5a14e43179189020252ec3f3875f0be628cc3e28cc5137d0546080815113a548ce113803117422d1c5d48b7d24664a863018b6ca4672d6c3a78aff266627145f88631166147260188e7913be44ec5d791ab984e46244df829f19060f640d5814d04ee249a89dcbb516b618dc5d78cb922762d1a73cc22700622e845d486db0e4a337499988190e9e51045b68e792317180c5be513ba1122e5c89d87871a963e5a89dd089233e44ec49390a1137e14fc5e5513b82a64c1c53090bb852e0f62850c927251a26fc14e9176a113198498e827721120a5c3e087c3251a054c1ec5089852e467c7e39177137d321637c8c851bb93f0e0d98fc29f5b0bcc1ea4f8f8582305269dc3210f8646aa021d31d0652198413b820b1a7609c401a933b27de010a77fc203073a0d5448188fd18424724466494980322522743c2770f863bfa700d24508a6125a50fccf119b63e3c4ac446f803603c201ac3a9042e09ea018c22708de00d40188a1f17361a1c980874f1c024da4a858665194e48cca1a4e018e9e542c33294d12275287e2378e01044e00c43a78035143e4274a1385ea9c0300d411380310e9e287c700904d0c5938063a7913f18851fde3c1810113f644e43fb95149b17306431293e6983b032c7b5446f806a11bc0184bbf87be0e64233446f8f0604043a7846e93132cec19a8b0c8af31be42ac877e88df539c8048c4286ff05b40534035806a00c43a7909d044e2624a5940ad93da34342bc403586fe089c018874f006a2d8c4c4938e806b0dfc018874f177e02b401a89ed13d63434650860708de2e545c786db1b8a39e48508e0088df089c4c4403588de02b401a8bbf00621d3c3038d8b286511be0569351006a2efc1bf865b08dd27065818f551609262632d94a7207e45fa237c60b0d323a1c8578e48815b2efc3928c1d015a11bc4f68cdd13122062237cc1d177e27042374ce78a82339c0a686670c65270660e8bbf06fe00d440d885110aa1eb42178efb0c0e25a44e085410ed6290c14e93b11a9502b61bf80ad006130761bf822700621d3c32d85eb020240fc85d8276977f0dfc01a80310e9e1c9460e908923163eb44f68cdd177d462e3a78b650db6196c8c5923393da34346e285eaa3171d3c7d6cfad166942263a78b3516ca1b6c73c89ed1f5b379c58f4e799a1a37140ab4c1d80621d3c5b5881b16ca0dfc01a8725015a2c1c60e8b611cf2271c4e28ca118ce31ec4778d4114322a7c6b88b6b1036297c685885110aa1eec44c844d163d30763a78b650db61c9453288191343271c67885799b8a45fa271c81b07ea3eb2056c0ef2442138c3c280ac89c74884aa58e3100ee0f44a0e89a102010dfe01a822700621d3c3928579279e0dfc88e93cf23161b6c9a884e3183a180c5318aa3143a2cdc584908911c22062844c33507d6271c4e28ca119b6244c6338c7b1c063ccc42a90391e6a23ac0b8816706b607f480144e39432297c54f8b3516ba2c1c2718e7994ca2062271c9c7138a32846338c7b1e663874aa1437f8e9e44743a7918b0e9e310c40d86db0e9e092c3e687250c1e1aa497384e31cf2271c4e689c513a233c46508c67181a31ec44080691a1621541bf8c6d2a36180c551826916122d2c47783f507323eb66b4843f12de021c0b692a086ff2d74583842f153e297c50c881b194223bc1bf9313169115e611380310e9e4c5c2bc93ce9a774b9c99245798062) (q (ReplayFast.packedGroup 6 0x1d443a9872514162064302838115be074c0278d43026a2cb407a810507122c545ff836d131a371451f89ed196b36bc6d28a910e3a2eac1b584e513ea23ec28f94a31dfe175c2d9820d1d9250fa51fcb2d0d0e29ec55d86a90c1e26f49ca842f033e112c201849112fe0c8c18e8573263a541c51f436d98f631344de836d15212ffe27e8cc50e4a181456f88190702013c0e98135165a0e2458a80e70d0e350c08280f514f628d455d881b0db6183c3d693b90f721eec5ff819914a2528c77f81db041a24247298ca11226319c5a18f331cd60cec1f78d7712b129464fa854120ea29443b54a0b8062331427e8a7b15761b6c35481c5044e1d443a987250c1e271c4e689c519e2303463d8bf1175637140348cb50f72213c5058b1512fe06745969089871235f265ac9c518f632d2505c4fd0f5a1ee44278a7b15761aa430789f512fe062c0ce8a0b1dfe3f1e56f839316593bfe1d481d3009e350c09a8b2d0206528c1068e5316864cb48db8cb3045251a2729cc3d0a7e53a2505c19d1416368e3028ade94170ea40e9804f1a8604d459694a31e8e0df41068b4304520b9614f81f4838b00c41138725038a368c1728b9d17322e7c5a887af1036282c9368e1094171ebc5c68b9f14de2abc5148a0b27ae2c9a505c9c7139a27146508e2718f6466c4de843d2a4a1ab63ba864d1b510b9639282e5174a2e9c5a98b8f0d5a282c40d876f138e27146508c7b22e636a4428910910aa193432787b7087e3d82356cb8f174e28b45398ab30d5a282e9eb8b288d5b1dbc4e389cd1942389c8b98da90d5a19343e887b72a490b965058bb116b21ebc1728b170732486c4e689c5181a31ec5f889d709ca394c8648e0d901a1a1c597884d1c1a17fa729c8531c3f10ec59742e594162d643928fc714162e5436d89c719e237141724a0b8e4a13f440d8abb146a29ec5ab8b931c3e2c541cc8819138e27344e28cdd25be32846338c0d18f628bc68591731a8201a45054e1f89fa1c9470f93d71659387e27e86db138e33c43048dc5179a2b7a6d1c1c50062089c6d144e389c654fa6d1d53f09c64d923fbc60116e5138e662937109fa4baa0e2c03110ca089c3a887530e4a07143fb86871bca368c39284e3173a2e7c5a88b0f0f5e206c1cc8e1089c71754354824b0e4a183c36d84e317622d6458b89a12435138e27e881b157628d453d8b57162a0e6440c8e11138e274466e87b90f7632846338881145e45cc2714de58cb64a6478b85eb01da14646fc47f78cb650ac8bf41c58d3200c411387250fee07146d1cba517322e9c5888b5310364ad20e2c7f70062089c0e2872514522abc5378b9f16a22c3c934839919ba28bc21d8b26838b3314392822700621d440e286a910ca1d4c125860f0d9e144c6e18bbd01ea20644e28c7b17e243246f28b59162e387c59741c58c6e4fa436d86a90c1e271c4e689c51942303463d8bf12a3607144068a811036275c5ac8b1709ca0e646e190c9165e03d44268378838b368c5d88abf0f5e275c67d8853038a21426d1c4fd10622d5c1fa8b148fef00c443282270ea21d4c3fb8ba517322e9c5a9881b1b4618dc7298ce7984e373c3178ce7029a45449764da397b20e3459447f78062219411387510fee368c5ce8b9f16a22cf43d78ee70c6e394a6d1c031198a1fdc43282270ea2394c33090750c0a368a729c6d30d9e144c6e191410c5d379636d89cd181a546c4e38cf118da13f455d952d16ad368e98e822700621d444328ce70db64d443a987251b4620641c08e5313d63bfc2398de4a0eb143c21393f09dff2b34567948315bd394e392881907024c7431b8cf11942371477f84731ca62d647e3d3d7165d11ce10b89f526de453400d94651f8e46bc2394da3a63a18dc11380310ea2219467393510ea6271c4e28cf1194231ec6e28eff1b4637969dc90749b470eb410b89f526de0d848a68da31bca3f1a77fcacd159e32e457047f78062219411387510ea61fdc5b98dcf19ce454c1d694fe8fef089c01887530ea221943fb4e79829a03c23fbccc50e4a1fdc40c838119ce454c6e7c217041a4c74a838c27299d339e32e85b90d9d33165bc84fd16f51fde36d89c719e237146508033267e489c2f08da9175900ce4fa8033184e1b4c317925f295e533c0d0840b042e28fc9ac8c828067198432e931d22a2085c14b917725d900c601887f700663494018822700662bfc5d08ba90db61c945ad83a31032271c6788dc5201239e2661cdcf107d00ce01880330fef1d3c5b687f72999010e05b80d8806700c40198cc3168e010c34c8b97060233149834cc3844e1d540188aff00662e845d486db0e4a010c3fb8e791dfe2c645d7839d205e330c40c876d248a27340808c0d19ce1a8c35290a09dff2e5ca7a935a9cf300cc018933c8fef1a640194043844e00c457f8bb500662e845d486db16b639e499983a313be271c6788cdb1b8a010c5cb933d0c122b8c5e68b1907ea080c1aa835d101a032c3f3cd8d1ad1010e8bf933c8067010c6928032808700c43fb8b9700861d3c6fa404380621fdc5cb80430fce2d1c0198301198b33146cbd16326b53316018830124422e5c3048ae3179a03ac1d588a9a40604023fbc043006200cc430865b282e2db430590af15c5010e0188b7d1fee010c0188b7d0066089c3fb88a898c32df448ac60515c5) (ReplayFast.packedGroup 6 0x2ea45d98cf1198e07dc36d8725136e1dbc5418a3d15861d4c1a3803308c23bfc1d48b7d23b207146448d58838b3284417882d056e194c89089d31ae100ce11380310ea21a640568ba117521b6c6788dc5176a2ecc650876f0ea62d6c432918d1bca2d1c6738637105a00cc99a40ad815a089c1e78b8d038a00c43a98725108a2c3c9f68b9f10362e745cc87af14de2abc514846104961c944e389cd138a32847138c7b2066350442891090d1e22a48cb8b269153021c77c88f9233121160568227079e2e340e28601150a0db45b944e3a2c603ac5e688a924410f3e01880ad038a089c3a884e3079e394c11380310ea61d440e280ad10c6138c1e78725147e211458b8a5110320e245974a51844e00c43a98751038a02b443184e3079e1c9451f8845174e1ebc36d804f138e27344e28cf11c4e303463d8dc513ae214442b84e5261e4d44217851f13ea25a42ce90e3270a1f443b69154908b0ebc27e876f1622294440d89c7138a21146508c7b0d461a9475788551b8e0f742179476947f13ec51f8a7f157e2e9c5ca8b17165e1b6c3d7868d0d1e0e2419992cd103208e44e389cd138a22746068bf11286275c2728d6d1c1a256251fc4fd10362e3c5888b290d1a1a3c1c4881917b2271c4e2864d0c9e328463d88ef232e3d821e7cb93162a2a045d28bb10e4a0f3c51f8bff103128fe5d286db15022ec453d8a351576271c4e28cf11942319c63d8dc511de350442893fd10aa342c79a87ad13ea10bc51f8b42879f29ec51a8abb0d1a1a3c59683891032271c4e689c51942319c6068c7b11de0f3a7a1c60106da2de2271c4e31bf6394e7298e799e862e3a729c4fd263137ee5c9860915bd138e1b684e2941713f45c9436d979a458c959930c815b071401882270ea21d4c0568b9f10362e645ce87af0e4a0db44288e1113da36bc66e94030d321c9477f9363134353fc5b9436d8d322e7c40d8b99173a1ebc5378aaf14521aa412587250c1e0db458789a115b20e7c40c89c7139a27146508cdb1c4e303463d9033137a067c5938333232e03444bf8a0b1c5a2dcc3b6865b192604048054a0b8f5e26f40cf839f06663adc8cb8dc112fe082471688d50eea3ab24d0cb0f103629bc55786a90c1e0ebc0e9804f026a04cc59394030196041419988191ed627141ee8c7b17e226f48cb84ab085e25fc2488573063a0f9a1b6c6990e4a3bfc5b9836d13da36bc66e926b29fd0db65cc8b9d0f5e2e7c4de842f06da36b41d486990806373c1ea95031cf20da21b6c9bd033e10bc1d48a6f155e1aa430781d3009e04cc5938dad020a465c20183d512fe0db42b983e6815b071401882270ea21d4c0568ba5174e1dbc4d087250d32282c588884514a337ec40c4845974e206c5d289c7138a328463d882d1bae214442288550c6e2cfc3d69189085e28fa505c699174e206c5d2872507523bfc5ba860515b6074c5058deb10a218dc4f786d11c4e16743e849a1974e2e943b78725134220641c08a51162237ee1c48b2894a31a1c5d3881b174a1c9477f8b750c0a2b6c0e9804f02662ca40828a0b14a227ac4f78ca11c4e20b43e886371aef16743684a5194e62acc354860f232e26f44ed842f033e2cfc4bf84030ae62f9c1b68dc69417013c0e98133020a1eb49dc929903a6013c09a813301ba039c52894a3041a394c8b28cb30c5e371c8d7931c93432e9c40d8ba50ede28b45398ab30d521c9430789c7139a27146508e2718f62fc44168eaf1c5a282c3db884f134225fc588819d21122ca2505c17310361f4c3e889bd0566451c2a98dfa93430ea45d38ba50ede271c6508eaf07ba206c41686370e4a27347138e2d0d0e29cc55986a90c1e4ee43db94af12fe529c317818b0a72371c5058b7506da14663028ada86db0c740e9804f026a12442299338815b071401882270ea21d4c39280ad0a32268440c869906da2b84302839f16f63bfc58b436d8d322ec43d786db0e4a0db24d0cbb10f5e1b6c4e389cd138a33c46068c7b1b8a33ec428885704524c3c9a8842f0d3227d44b494cf053e320c3be948f2286497a28cc031015a071411387510ea61c943438d770cb6268440c8eff162e0e7c57081d30da214648bf4effa0ea282a6bbc687006202b45d887af0db6071411387510ea61c946628eff10321814570836d965e0e2458b836d13da27bc6868da51c4e37144eb8cfb09ca08a46bb50a184824a6a77fc031015a2ec40e282270ea627344e28c0d18f62fc44eb8cfb09ca160477f8b17157e29fc354860f1b8603d459790890472539277fc68717621ebc1b64d778752074c02781350a3e039c2ce85b90fae01dc17f803486db0ea459789db168a373c64440ad8db6071401882270ea21d4c39284fd10360db46bb89a110323bfc05688509dff1a6477f4d7789fa1c9434389a1103235dc83ac4d322fd3bfe32d93b90c5a14e46bbca0b196b2c545ffc3891659282e32d94b522fe373c9e649a18db626821b6c81b09fa1b6c0e28031044e1d443a98725198a282c5ff88190c0a0e0456f81d3009e04d40998b2d01ea04141c48b151aee0db4428898d13da371465a4d7781ce1a6408280f50f5a4ee452894a31dfe08346d78e5313da51ca5ffc81b0db6271c4e28cf118f6371442893fd10aa10bc3d689f528e628fe77d8969299d282e0188cc5103613f436d81c5044e)))) (q (q (ReplayFast.packedGroup 6 0x1d4c01988390cca19a460c866b0f220c8c10581011992089c01887530ea200cc41c890b009e02ac39289f5152a20644708601161a3a0e1c48fec952b271c4e68cf1181a275c54a84e521c617142c5863527e205540494cc9844e00c43a98751006620e45d58cc900cf322c03386690a7204042b885af29c538fe4118f1a9993242c5c983af009e33244238be9039a04d40748e9299931994749490b90be074c848483990722e8c01882270ea61d4405588391756013c485876d1991242e0188e8310d2242c055883900662d549dc8bab1626486c4e28c7b1c3620fc3348e3e9d0720e45d1822700621d444858753015620e45d593b9009e00cc5aa8b132436271c4e689c519e2303463d8a951c3616e471fd2411681242e41c8ba3044e00c43a98751015620e45d58033121621a4420876d009e33265898b551dfe486a485c83912162e8c3b6803110723cdc5d5490b8066197c4234839815600cc392860f12163a0c1ee88391c7e1db45f48c17030617bc6644e3f806238fc434890b107e00ca71fc8391d060f7405580330e4a183c71f876d17d2305c79a8cc99e6e332271fc22700621d4441c8e8307ba242c05580330e4a183c08089b7248245fc71f8cc9956629cc5a98b1116ea52dc59f839910460cd440c8f6b138e271406a8cdb122631ec70d88551996332271fd3e9139a30344eb84e5298120e6741890b015600cc11380310ea21c945d28b57162a1b6c1cc8819138e271466e8cf118f6371441c8869107e2fa40c185f31d4120e671f883917d2305c0e78b430da61a1ca6f4e3f96ae26dc9208e3f16853a0e485803300623a0c43488429d07242c055803300621c947678e0d039e211c3b68e831e6e2d4c58894b7167e0e641ef8335104620647b589c70196244c7ed81889e6f089c01887510ea6013c05587251dfe4fa279ac0e91e2d3bfe3d78725138e27346788e27181a1f442ce8a958e4a1b6c3d78dc515293b3e392860f157629ec5ab8b15073220644e389c519b6244c63d8e0d02be3a0c5a18823086a0f7c19a8e1b29be332c1e18cc90d0e04dc6498b789d0701c4729c69924bd38365f48846921702ac019822700621d443a987250cca3064335865f1c1a3a0c20882c71d9e0e0440c89c518f6242c7294ecf9d42013c13d82291d9e27b46d28cdd19f620645a9839916213b3e48590dd16a6386c59f490b92163a865c98e938c022de2741c0310066197c434866b111d394e734937e92171eb483787af1f9a47e459f8399050e208c1ef8335121538fe411843507be0cd471f4e0d806200cc32f8869183219ac165888e9bcb25a44348a51147d02ae019822700621d443a980ab083238346f288471cca0ea41b08273042e01dc2b4856d0ac6147c2fb862c9c1b00cc055822700621d4c1d48e0d08320d82706cde50752083469f8419108e1e3c5f487911c1a0384a22854121c938360a68e831c6137961d4841928fa3062673c3a90832013c673884717d2373e0738ea099cf25a420c8c19106e085c19180352992082c1244a3f8cbe2fa40808a3f108d29461d680e7039e241251fc65f227242fc41c89b78b725452055c033044e00c43a88753015621a44b489b70cca17ac2f78843081e51824e9c60915b926de019803110d2501c4b4d1e5227102ae392865f0d3218bc055929922fe143c271cecd1b8502ae34c865f0c5e529c21380ab015a138c9aa8ecd139a370c60684e513ae2e8a271c6990cbe18bca5389f50a7242fc4fd879117d21f140a58367041a4f62056cda316f102ae34c865f0c5e529c1d680ab015a4da42078371029a0d842b18473842e01da056cb5529e62cac98587ee81570eb434c865f0c5e529c29c90bf08e61f149c34033815a00cc5cb80ab26b507864fa89bf02aa25a4659845508a64a32055c0ad0e4a00cc05581e1277602b4392822700622e845d98bb517521b6c0198b970ea202ac0f08b190c022df43b78a3d158613ec4e389cd138a33c46508c0d17e226dc6638dc51bae07dc1028b4706d6203499a88a909c627d44df48a9853e07d4114871f16624e443d68377085e39ea271c1551e6d0dae650882f069644520f0cb970c022df40e2c36d26b502ae0568033172e00c45d9822717422ed43b78ba90db61c945ad80ab1632510490d83f5138e33c46508dc517c2436c40686370c923dac7c28b7c815702b40198b9726b602b40198b97044e00c43a983ad0c02138c5be4033815a1c940e293bb0062089c3a880ad038a22a43a9803315c618145be86991dfd00ce01882270ea202b40e28725115220645da875325322df499e8033133202ac6ac8dcf211502ae1c08b3117662e845da876f17521b6c5418a3d09f61c944e989df1a1a26dc66385d7097a23ec0f0836b067e1c7c67e886f0155274e0e9882d1d2618dc10b86d10b724ada454c72516b60f3e9eb8b30838b089c0568ba117521b6c4e38cf11b8a2ed40188bb3198e1c944db89c517e23284354876f147a2b0c3a887530c1e1a640198b191bae08145a381c5079e203499a89f511522b8c3028b7d0cb6402c64948a996320ebc0e9804f026a04cc5989391019603d4a5183791ed60a7c422c42f1d9d0f3e650882f105a0ff41a5855721da25ba0e2cb19147a2b0c5ad944117c20fd486d880d1ed6155c0b885e512dd00ce11380310ea21a640568bb51742) (ReplayFast.packedGroup 6 0x44563348c19217e0b344204431859a0d820cac431032943b6a658bb2a1c70bdc12450dd97621ebc5da50af973a1ebc5d05091812e521a847c56f0f5536b66d68ba09783005c5e050758d9e161c2ae85c2a07b0b1416383668aa300542a85035a5fe2cda805c2c50596125a7f6c21905a1118e06a84629fb723a47874fb7976e29a279bc9c517e23cdc5a04f8b974a2d5c596863115f53cde5d18b55165618c457c4f1b96aa0e345954f17a09e18bc1658eff82f201da43bc46708d20b540c688769cc7155ca914e53961e1b6c5884e0fa84a2d2a6fbcb5707be2c52462c8c5038137962b0862e9b8b45243174d8784323ee2673c3df1ed5335629f8a68992744cc9eb8cf8885330541608428983b0ea4106836898370ea49e14bf7882a51f25dbc539183529661918490947f15bc31649b7966e311c7808b2092d3237c1f591ea92171d246214827903e4f020a8c40b02a1168e1ce8a588aa3005c00c898686e71c841b988cc8a37180c5b544df83a21b5216bcbb705ad089e0a08cd50621043e2a084de820f01c4a0e406781ce4e1a019c103008100c60338baf00ce043c5cb803300622fa4335860116fa51449ad4031844e043c01980310202041c033810f260d0ef614b8e0f17f626fa113c067021e089c018803310d22ebc5ad8ba117521b6c5d989691632486c4e38cf11b8a0ef2231c0cf17ed0ef67fb900916f9043e113806717422ea436d80330e4a197c087890b10be327c5718b19073e20644e38cf11b8a45fc1de410f80ce2ebc0338b5b044e2e845d486db00622ecc5418a3d158600cc41487510e4a183c087876d17d2057c2318b192882486c6cc89c7040a33c46e2922722fe2df405584c3019e0ce42e680651ed625641ef882688c700cc11380310ea2019c087879117d21d4c6f28fe118c10ef63028b7c821f2d6c32f810122fe26dc5be89fb163251040878ae30aa2034c5a383df278d043e5d98b5b1752197c08089b713f62c6490d89d1110227145f889c719b633c4a20917f16fa1aa45d08a83147a2b0c392810b0aa22d1c19a83df1f3a48a49e380cf01561dc460188c51662043c6c3818f0381019e11380671736019c11380310ea61d4401983bd150a019c113803100662e645ce87af0e4a118c28d85a313da33749f645a38f221e3c2d1885110ae208c2178fb71679168e34394f11b59146e11380310ea61d440198067077a2e3428d81010c0217ac5b9451b8cca1fda231c033044e00c43a8875319ce37921decb9b17322e743d787250a362c3c2d18ad9073e20644e689c51c4e31ec2318b5110be28fc1de8dac947f217c32f8101136e4a4a231cad9073e197c5cc8b9d0f5e1c9470d8b3d0aa21db45f48791182e0ef43e9814d24be1a1c363885110ae062440684631839168e5ce8b990a362c3c32f87af12162d4490d89c518f6386c59e85510f22394a2a8c65f020226dc921451b947e01c45288fe1134102ae36d80aa877b2fa43358c171085041e33285f325e24c6c29c9444815731245fb86f480cf041c05580671cf22b6c3028b751e2e3d4434c8c92820f00cc0558067020e37dc1de8551199217bc28d85ea8aa31c9401882270ea202ac03384fb020e0ef49dc8b130eda1aa45d585a3138e27342a88cf11c4e303403092270fa2275c2ba8c6d8b56127c731894e8a373d4496043bd8e4a089c018875109f600cc0558067020e1db45f4815f0a363bfc1de85a3a2ce20621dec7af138e27342a88cf11c4e30346368c49244e427c3e883bd13ae08142d18065093e25142764eff9dfe00c40338dfa9dff00c41138751006602ac03381070eda2fa40af851b09f61c943548eff0aa2206490d839f159e1a645f245518f5e271c4e68cf11c4e30346368c49244e427c3e889d7040a154478d4eff8db61c9456f839f1032271c6788dc522fe40f228dcb1515923b3c3928605161245fc260851b160a3bfc1d288189e3715d48474df78cca306432f87911bed38e641c8ada820f019c08081071c7217ac80d4cc989c633245694e39820e019c01986650cbe37de5bb86051993180456b4a958c0a2dda271c6090c0a2dc2083c03300ce041c56d84e3020217ac41cc60516e9138e32f8e78820f041c019803109c64c6c29c8df689c7089c01887510066041c0338e39020227d44db8699296218bca1686d10a26138a139d0e30b8a16343b041078062332401986691072322c11380310ea63064191820b0ea204044fa865f0cd6019c055872527b237ec7078f1b152a145c13985ff27e25324083853f07cd3c6e40c91671d9f40d45864e0f852e45da664c6a30c4a538a41cc725006200cc332865f10d220e475087af00ce4d544e2934b18f639a241cc66924822102178c2f103e60922033c22700621d4c3a880331072019c5d1890b075e013c664878f17d219ac7074cc992162e3c1d7804f1992211c2048c8b083a14e4319944522ca04c2664c6652605019e11380310ea61d4401988391992019c78d86db12160ebc0278b911d9e18045bb85eb09a637143d2898d06460b346268f8b04f53c6e019883900ce04044858b911d9e17aca024ecf8cca5012033c22700621d44019883900ce089c01887530ea200cc41c890b075e013c7678f1b0f1e2fa4707c1cd026a04cc074817719661714319862f084e383a78dcecf108e00ca767c2270062)) (q (ReplayFast.packedGroup 6 0x2a42ab5c1f701963da2635cc6b2a722e72635c74318d555a6a658b9d0e7a2da2ab2d5670c022e3c5928b4f2aca2e32ab3cb7516962c845b995658e524f5aab1d1c706ed55867a08b10a9971ce4a65555f974655763948b9aaab72e3c3968b92aab330fc10c8076978b0e345e243e187c2119c15483bea5f31e2497c91eaaaaf124c24c924524c60b3c0bf842aaaab0fdc6e05553971e1ccc5b05551a9ce2d94aa7c73d173152f6a5e8b3aaa9b53fc5b287411749551e59583331ed5551624b81290925550e8408818aa83013c096551daa3a18d2a9dc04f04fd4e9e4e393a6a90b51a4a4255398e7e2beaa9bcafd0ede2beaa9ac819138e27146788bf10dea0dec593552d876a124290ad143242954a65cf8cff174d549e1d9827ca4a71d3492948d7a2ce235c5645523824e147aa8fc24904f954762c784b323213af61d78ebcaa2b08543864c87990e2062a89c2bd0921516e26990089a9751dc6a55189a31218b43178539028e09dca2d550f843a3ee2a85c6071355541e44c9068a95752ac1e35503a9ce1ccc39a8781215a2bb2a7fc72d0e662da2a7cc325042e0a12a75d4bb162d53a61098708a9cf1ca43998b62a9a31cb4a6854e5995601dc42382cb0e1153660758368a9af0eb490854d18e822d9285ed0bd1085533e5cf8b17205e2bf2a65c74116c553165d88739173d53067848f6aa97b2c947268b4ea8e351c459d54bb968a4e745ac54b5880a0c642484e3d838e38f2a42cb9f23aa5212a58c73d0e7e2bb2a50c3f51ed5526692283d2a92b4b042f5548f837611a2a45d3d508160afc1ec5487802a006401f41d983b205f40c085eea907077c0598876a2d71cec8b54e559caa2932a3dcb431e022cb2151c095054537be40d8def10a1387e70f8b58a8f320c43b791d485470a8c1ed46fb9a1a1bec1a788faa8ef0a5c3c38762912b01cc44a547585260f62a39cfad237514ee04c80970a7618b2a34cb0f06662c9aa32c4d5248151863d68ac0a4bf01d432e925ea89f50445704d279a4e51e45a94f1386663c4aa25c9df105d512675887a2a87f074436c54399036215468e8eaea8630a7473d4ac190362b02a16c2cd044950ae4f8862ea8531e04a2b5427967a2cfc5a38b4309fa2d12a0ec1d10311506614b90c30ed1505e9fb87070ac601daa09c81b1a3d504656d8adf09fa2b62977d2ef16a54ffe4fb8468a7ef1c2c16687069a4f4ee469353ef96624c0c59453ed83ae054ca819397011d075e04a809703ad4fa65d9876f174146b65888b19162e46b458753e1946229dc55b8c049b8328a45378aaf18090e1e1c38dc0a7bf2cec5a78b250c622bca7d6cfad07b14f3640387fd05de0caa9e4c22505d54f1e3d18706a783149429185650b893e2e7c58b42a77b0de47a3944aa76317641ab538fa8e63c0c87a8856a337466c5d28af70e8a2d928c8c635232218ba9c4c38307162b926bec3831af94e16a7993629d8b19ac60c8cab1d894de6167842ca6df0b2c8a54dbb9b76214a7f5cfeb10614db629f8632a6cb0cfc4395363a772215a662ccc516e930ce3d5908f18654d863ca8e7ca6770854172533780e2087461f516fa2a201dc0a690c6937f45bc4df52dba2a2454c1b1821d01ce01da718c78b1c613d363c492db02031c3408087088e5f1cbc7a64ef987e23be2151d0b305454cb621b830508d54cae4428d71009a07fc12f52e786660e0c973914083af15040eb532789ca147298dc85510a210bc3d68efaa283206c199843b0706450298bc541053e023a987c49b05da1252981d47b165d33166628b7ca5ff207c4118bb4a5df51e45a852eb8436453c175c28505020bac12452e986c20874a8052e7802243ba96fcd1d1bcd26ae00a8019002e26aa961c5690b894ade191821920a14ad60e486d2a567135403b45778b0a15dc3ea4beb8b7e2faa219c43327394abe3b9820518910dae014836aa28b3fec8a252ad809e522a4fcc39513f14a963c493dea46f006c91b520d8cca483294fc6a901fd33ce3a48cf2a403105c9005267875a4ab27e9c5c924cd3d7695f8f5c9ab7216c9618e5b1fa5277642f89dd1ab6322a883d129220d469641091a48447206c1115017a252405a8a2c81f228946ee0aa91ba802300ec00849f98e7e27e2896c0a3225939ce8948e72a46f48dc0ae4907a252241a94dc0a325d14a4e22992eea41b4e248044c0f8eba303a69dc233241901a63948068849f0d1c12742358dc608d2363c6c71a7549ae3959528932f01d44cb4c9d90423272933c81d24cd46f643091bc80970cd402552698cce5142743c0711d0d00d6191803483db1b8c0f652658f364de2919c335289d320640f8c80a42715bc9095045873a4112846c85f2119136e1dc84da97770d1c5dd51db8132476a8abc5e922ad232e42f88caa20b12c48825143859e450a828c3af20a147de05080a308d947ae3c48708846b1ecc11a871ea3cb1ecc011871ea3931ec45ed51af8f02504a8d5c0b3200546663c487071bbf466438441dd83ba377a8cfc5630f4940964038e090b8124d665c89352049466e8cd87370e5e2bea8cdcb690e622bb28a7c215229d46669d6917fa9363d4c3b451778d92149c29284af27c1453640388050f0e1f2a505cb95171a2e3c5058b96998b33145b9514191f628ba7facff5145d03c6062817701e144ee2b78567100d) (q (ReplayFast.packedGroup 6 0x26ac291852509ae16fc4ea86011291324e038829723f112363c691cc88e710bc73d829708e64b6403b4473885e006400b8073029a27c4690406b92924a34353950b0032005c00a89870e5244cc035881919260e441c48393130a237c239898a80d7006400b8015130e1b6c3949133096e0114a438687138e27144e88cf118f6220437a86f91bce1db46a3898300d641b440d8d1910aa33e4217906709a64c4a035c1f72266005ca43801900d600546c5837111be0e24101898504fe0a0417f848d19f210ec8bc448d881212344244ef98bd6189425a4d7b9af64cb477c846c98ef10ec71d885310ae03d4404868718ee56e627285fe9d6b19b475a559999de03b46964103809e0eb408281032b320112adbcb7d0c922ed2adac781170944de0769136ab6715ac1b393af0bd219f2ad8c391166132966528818a85f450c0c3942eab5f450c0c3870d285f15ac258942f00ed17b61d485ec937f043c4df457d8afa14b2ad6cb2916621ebc345882110a13bae3458b849cab3bac5da40c3949a030c72a536ba6d62cbaad5c3d907a606ac69950f5885e0f4c26d4fe58f5a4fe226dcfe509b643d2ad4cb2308762d32ad3ca7d00ed56965ac86411695568e26d8f00ab43026419544e9846613a43d88722a15342cc85483d49de31a64778559fa2a2134c5e65597903636a4418854f02ca48baacacb5b16322cc466c8bb4aaeb49041ea547d96862cf44eb8b3ea7f339a487a8852a6cf2c345a78b25087635f2979c82117094bb6a3e8076a58729146ce93be94831dc452052b996622ea4119808a9c0f430c5d74bdd89ce13a45ee424d98921f4c04482b1049a4d726cbcd97172d18e67038b89172a18e45bd52b38d3e233a92bc841107e104472d521f99b62564280835d067221b41f98d709feb0fd47fa50f3a286495a872d2b72565313e1418281064608922d7c077195639f2130c329207501061d7804f2aea0a0a01ac035075e013c0988ebd01ba071c02082610b5e17fc27993d884c3010401a88ce8083010401a804f075e04c40758d4304c23bf43a6874f0cff56746624261806a3af40e3804f075e04c406e85af189e013c1d780351d7a071c2d78d432b2e098423945af841a428400b4473809e0ebc01a813101ba03ac6a190f284c3007c353803105d614842394041808200d402783af0262037407595972b2a13cc8724041809e0ebc01a813101ba03acacb959521ca10646a1804100ee085c9764041898e148c28f874f0b5e4b0c2b38846806b0ebc02782610e9a00c41b681032b2e19fc20c9595008213cc69f8361023a085c13680770922131c01a92b90a3d3b962b7867c8cff487c33f8035820a040c13080312b2e05641d7804f1dca0c7417b827b006a083403b8041098e14dca824ee587ce117c27a840307b20a5c14f80770082131c772467fa43e09843a6836d020a040c3a783af009e1e84acf804127f208349b392f3084e42841f38cc50cfe166c34f959cab3f565c1b6826100621d34027801f09e64ae428f84c724c601dc10b803527320922acbc3af01ce528e0e68904a5734d9c25a855d0b0e151a90fc10502060ebc027921f27f213cc28f92b9075e528c48281cd1835528e1d780e7023a565a9fcc041041a42841f384f50a3e16bc9fc521f820a040c1d7804f294604740e6921f07ce306c2638041041a428290fc099243e007c26382492b3700d403b54a386da09843a692f3020a1d3c1d7804f120a039cacb84c72946083485083e7198a566cacec6011415566e34f85b90a3e266c3685595841a10649764261820a09841d7804f01d6039c08e9599294656542798522ab33007c106914f1a5e005c27a9066ab2b528c263926300ee0c8caca5597a4c6296403b5595ab26092414155938132025418e8283155a124260dd263255601da130c3af009e0d8c1308283090a2412130c3af120a0ebc1b28261041a0d8c60d804f03a61224098804f0492026417c8ddb0bfa4f02066c39f06720332ac8c58d0b321b5aa2dc5c9171550961b1915301da0b3403b4a3787ea10ec8738a2f13ca24046d7888106aa28dc87753859b5e28ba960d0c30e1a087410a91ed0ac201da8f8c85b2269388e08f85fe8caf388c8f8865713ba2eb232bc657280d4afeaad8601178548360c8818f06f1195e5d68e231722181c32b8b669c472eb48f88699280e2eac5cd8baf27722ee4980867f0d0e2cac5d18cbd15f21a943518d47063a388c1a383a92419388e3328b1307122f449668e11139a08a49b48e2708a64bc417e876d0586388ca2d87a4a41b19948048f59241a4b04978856d0f8a0b346448b12a3e347c45d6869910d24afca0351f1975a1a648f8946d17721a1c5d7938513da3374ab393d7284947c643486652b22483263ed3d718fa47c2ac8d0bd201129c63c38a710ffd563e10e8708978300645e0558d8282400aac5ce33164156263018b489ffb404c1e44161831a05847fe55878b7e2d9aac2c661263a560e10c8c3eab032bac1d38acea2031dd4880557f842a1c22abec30d045e3ff4235557b943a2a8c59b8b211786481a63bc71d18ee4f5a7a4c7490b81035e7a480d6a323054c8c85579a7be2e3aabbc14103be0f1a7e7cffb1f9e4512548c7b315211ad635a87d6aaeb41440f78248aae70cec5a0557182820f1aab7c21b2adb0eb41b04a918472) (ReplayFast.packedGroup 6 0x69422a849b26a210bc5cf8ba7165e2c5c1c08d1b15fa0ebc57095e5211203dc4c9872914fe2afc0af9227015612dc53e8b7aabcb2e9c5cf8729121224346788c0d244e54a430584b709ca4e2e28e8b6a9a370ccc61d8d1b183d4cc636d8b2f176a0f6422b8b4519622bf43958dbf181a24344d54c118f0609dc3c087590f861f0400a87852bc206940d587e10fba1d6c3d6876d085e4cc45d08ba916621b6c9c583812bd2115c5a3833b2bca32c457f872b182157965a3842f16323564af28dd6abd31e0c3c087c30eb61f0400a81ab04ee1e143ac95e107b14e2e24d95e2a6631e0c13b87810eb21f0c3e080150f0a57840d5875b2716578c0d287e10fba1eb4217845509364cc4af695e90eda57ac6eb8b0eabd70e043d695eaabdb0e0459e95eb8e5257aa998c81b0f5a1db42178d1f034a06cc0d5863703124cc47f780ed0c714e2e0d281ab0fc21f743d6842f1732578c22a849b070257a49c58cb115ee1cfcaf5ce3513794e2e59f876d271557a64ec8c7b1379578e1ec8456abc306940d987ad0eda450c9988fef23ce0f7421795e324c64914af2882f176a2e245ca8b9f174e2cbc58b868b07125782af2c9df13b2337463d88532bca36b2af1d1e707ba10bc22b840d2bc620bc4ef89d919ba31ec42995e7974257965d487292775578e8f38bb517122e545cf8ba70d162ef4af0c7291c21577e3b185930ed13c4e7898d18abbb06cc00a55db9ea20f52aecc0e9030e17ba8f2c30d0e7609621a4c1e70e4e1b6c31f8643049a224486688db0df24d741a58348849b1c9c957877304990d260f3935d06660d248f2823aabaf2da45b58b6309fa2d921a7c34f0bcd57561ec83d303561172ae9c783170957464f8930502f601da071c0e3011d541e2f585ef09a63d44a78d24507a90e1e1998386a8531a3ca835317a66a4ff28ddcba916b62cc457f8631168d46be14f83d8984f46bc3c0942928ee1d843b1801525ae4c5c61394f1030a46eaae7c7bb088e214a26fc86109bd3d963708f64ab9b135c92955cb89921472017c6a1005d4a068fa92808347068c36855c98e121c1c10e95c789b201daae2c0ed0ce217baae1c2cd04414e569ca8bb2a7b34f645c055c18d16379aadfcb610d162db2adecba1171a1a2c5c055bba25228a2a93c45507a5542e22a8014a90f06bc097426d84da126aa31c0770cfa0c8c818545595c60e4c59853d98e722e1a9e0c23d06ed4bb61d48ef724c64bb296cc1ab0921019e03990bf00cd4b1e0a38632a53b19045be52478f0a16f43fe51cda48a115424b517996fa19045c5507f96022b94783906d846631627b9c85f191612524d7c81b19421cfc5ed8879180626bc3bc8c670f7a20b42a98da69ec754eca9342bd857a0cb2793cba5165a515457d4f1d96a61cd457548df809e237a778d07f1bf137560758d2c820713cc0814dc783fa001c86c835502de3c9a6c8c74d29ad362e01c803b0116294a173c85105ce2152660c3af198135d63a68d069a531e2441f87070ad634a26a3c7cf08d934864218675111d33e62b685ea9783026422e409390ae215441087af170d02462f585ef0ada1f12047c0930122023c00a4a49881e491c8ac4a1b9dfa4f02509cc7b1262284a4eac40f1082210c62e8cab0f3e05ec9d78215218d272e3b78eba88b30d641aa816f057611624d5c391046639ba4c5cd0b0f721604391498790220cdc19c88731ec622743dd871e930b204c40787351b7e213c9f149838f123dca4bec6210a9e20b24b4c399145d25263d68766855b0f2473582ad0511237e2df874f0a491546194874f1d1911ce11988531b7627b44088d7487cf0cd4524406b8b922332022c66f13cd00fe21d838306663fd2010c0e9039e04b200ac03f002e005400c8045004215449ec86871b8e4a343e487af0032005c00a88191c222714411882118f6260c4be8d4708e6215a01fc0170032005401f8cf9071a272a01fc381002e006400a803f07ce518c4c2913307260e244c588df0262350c01a80eb188501162a8801700320054022803f07ce01ac4b489d50c02180c4a489ab1b864f643a4874f1a423c7434392c709c2109c50d882100e644cc5e083911c2125a60358019002e005401889690d4e4f624b4cf1d0aa2005c00c8015008a00fc4c38d211356182c9ec898b0d0e4b1c8998bcd104217ac2f888df23ea19bc0658333071241b47b58e1112d21eb4a3b8d469a4316fc28f49879e3a371c2a880170032005425b91051a42262c30589ab27b21d243a78687258e261c77a8821103238444e387ad1a8e33c43b0876d244d3486690801700320054022803f07ce362c2ff4d21a20a3c748b188df0aa2005c00c801527b21a1c9639133104217bc1c480e91c222f063d68e991a8d01ae2a880170032005401f83e700d626ac30186070c164f644ea8949131644cc6908bc109b2362c2f79163019603a446f94e500ee3bc461f8389066641b415f82cb1ed60f644b44d8b8d823642690c5eb0be24a7436091f50d7a04cc8a68325064e37525e0c019002e00544d5860712924f6496386991e3a208430189d50c16262c89986870aa2441426e91130cda458c46f83891c221eb43b08d4680d7005c00c8015008a00fc29185250b7e252430093d913aa371c26b806a8aa3005c00c8015008a00fc3928dc70e521ccc3968bc10aa2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x319c0348c04a8e71dcc1f8820521462fbaa38c7b727e710f442953df87322f8e5e88ca317c541161ce904506b20d748668811057640ba9d9c39d0e7e3ed437c8f83057644929d5c339019e0d6250fc80b101e204c50f53a3a18657229c2d1f50bd54df6696866f01d2095c655928129d2037a97fc5ef04ae037a1c5c38b2af90936031824ca55f0e0c9c24d279036349a4c9c6db132549ee1a394c0a3e3208cae74a91829e0a8a393d50329fd057639392ae82ab19bc8f840e58e4e2a42047c0e5011d05260a4808e829f053c04740db81b6023a06fc0df011d037606e808e81e7055404740c5818a023a057c0af011d007600e80f282b300740ac401b80360572939c01b02b1042600d8108a4272bc43208aeea39f2f4c40c873515f5357609287890f022ec45d3872d1aba2d647508819138a31ec8f38bb5212f437470f8852a0ab16cc27a851c9d430e345974d5d8f12430c7508d5d0ce217bc28580e91fc34ecc5b54d5d9d421e248618b951aba29f2750c78926e21e245bd878117622e9c396812523ce2ed486e8fe110a6181430189ed15c22dac66e8ea110313f863c48b7b26421e043c490dd16f62ec4396851b0f122ed4217812523ce430c0e8878117621e2c3b690771d42384485886870b3a57443684ea1965e0e441c48afd1b222c5a695c0e90ce234aa741cb0b03d62ce2740c85129be4eaa0bac17f02ea46ba70fce1f176938c6b048b009c3308540fa4d1f8d162e0a68dd2cf16e927fe24d927b0929069e2178494824b346c3c48781002e239416e878d21861e2c3b68d1f00623864092882d13be27646d78c7b1fc23324a6b95011f1627fcabc93f90c023a5a092c6371ce23324092936b034e535ca80940b17a5386616e876d138e3284417882d07ba18dc4e28bf10eda44dc70c8cc9024a1aaca6b950127bd27d626589f49c330b744e389c5194231ec416939f1aef56dc5cb4d1f8f12005c5ca8e191a361e347f090c29a371e243c0801711ca1e34861878b1a363a84664953f260e4dc4396886305ba1db47188d1f085e35dc1d7937c9a3f1ebc4298d1f13d652e46508dd720aa51c2718c7af0e5a120c417876513b231ec42886b12bc535de3b681cd2aae125417f83dd1d01346e91092691115301e98e8d1a802f1e3498e90c3294e1a6400b862f0a82052e0a5808e94eb453c07083628aeb15d439142dda5fe35645a240178f1a4c7447290c30f161e243c0876d294e1a64a5782dd0eba18bc00b87c502f205d436988650bde301c7188e83042a35dc53a4e8383ea4ea417b92732a5938c61079492980f17bc36988652a021b442ce85c314ea0ebc4824a75a7463c1c6ac93f321da29d45a38b1917520fac025872d0bc6329253ad1a114ea2ba459f87af24a929d60f58b0115ca29d458848e59c621a6484b91cf1c621a1c861876d11ca301ca1c933c980f0534a3981b307ba3eb465948e5a186053421794730f02430c4728e310d0e1e248e7909724261db460389df19ba3a0c7ad4c07905e3abc41a95b7180d3a0e3c090c311ca38c434391cf212e484c74188190c02556a909c76d16f22df440d9213085e585475789d918f63a5c4285615829a51ce1ee83d4a4272df440d8b09287221541fa89ed169633741348f7f0e862bba84bd0c3029a1e3484b51cf8f12430c0a6878d172a18045bd9097a44218cc3ae83d9212e32ea718d0c3029a38c48d781870c5d38c6861814d192a1e343c493db2426023c8a1818528e52396861814d0f1a38c43ae8635218605343c591511f5a2394659ccb3002938c671891cea4274f6c29f863502f6055403b852f011d44560e986d09493061472e866501ca0afc5244c9f8832327c4208185222a32ac1668be90ade354c909867c8bb7203c405882d0bb61bd2b09c56f092a124c0c082c900ed49ee176927aa12b0f74706438584660e143959094ab3f07bc1225385a70a447a860d59f2181305eb088411182e397441f5611908619e4447560f8102020c3de4ed9945e0fd476c560d882e1242b05c0eb219d5826582843b1631581e0c182cb06be108a733ce67175944f691e8e5d0f3e44f2979d2f3175d0bde17b824688e72c145728b191f9a10ec2394a3786660e5451b560583d62cfab01d2ef16b1580617d8014a89f513c57155ff8eee0fdc74055fd828a0f6aafdc14511ca4d4c1ea55f98ce6322a81acaf10b922bba6b0d03516f9330e6b0866f198634b2afbcb4d086a2ce2064c0c9011d57d63458b90abe72d1c19a8b18a8b7516c5be55f1881e3da41ec80c502ee2922af7c1d310c2126a9b0c74926c157b640e8ca112ae20c430e83dd026e0f5aaf5c56f2ba146fe72d841b237d5176337945cabd3217c42455e5a7ce324c2c991049dcb210c7728840a043039c81055e3969e2e5c70d8b3a926724cc30d55e18e0e133c03b52c1865620024ead5b3108d003e4ea878922723174007818725810386070808ea6631e7cac752d5892a126c176832ca43f30c42b589829f770a1c3b34f63a20a164c3b147c18f821f0c00a4d1b85ba229a608c39504061cac36d8cf119b630ec37c8fd906b2156425e880d1026487a5e0cfbb1059264e39387b125aa1f423eec09717811f6e3a78f628eb71e043c282770f061db43d687c30eb61f043ed87dd0fc21f7c3ac801503560694af08c11176a2e7c5d393312bc6) (ReplayFast.packedGroup 6 0x337c8978b910b7e17f44e88881139a30344e38ca1103600845aa8ba326021db41fc88310c6e191c0b68b8508da0bfc40087ad1c221c7434384e50c5a4e0c28e5065a0ca433a897cba300422d5440d85fd138a31ec9f989c7194258646f98c012a4256da600c43f1801433e5d1955d04962e8c40d85fd138a31ec4e68c0d26021b348678ba300422d5440d85fd138a31ec9f989d1110228c4b0c8cdf0f9a54c46f8917d180656dc47a89f72c35433e01094f291070fe43278ca48bfb35445b38cdf11061d3c2fe4883a86e550a2fec88316ee00845aa860515ba2e8c9808a3120ca20643948a6f155e17f41d68b2b162645042ec803e8bfb220c6a88b6719be2ddc3008b910b7e181456e804f0a4e2fac27984e100ea01cc69785fd026224bc9e44d2f89e613d40278103026204cc06e81c9041a34bc00a506580423c6a441d55f11053d1627995ca8f97165c3e5488380422d546a88b6719be20641c09437074a0e643a78add1626220c02780eb243a53e486791f522c535460108b5509f6553c6a893d7165535463018b770c162b743038b9125f62ebc0108b551462271466e8d5118f601e403f843f12d221545898693253135465d1802116aa4bec5d789c518f64fcc27d954f2602273460693512a36271c65096192b6e015c1fc88310c8e193c4bf94ec993310fc9ff4595a2e220c2010cba32aba0082254c4f309923d12010c021172212a440c86010c122ddc56e836d271912a65d19301138e27344e28c0d18f6546c2548b9a86df0dbc4ac44a980422e445d78ba325f637cc6508a310c12180456e8b7706da2c4c6a09557186e2caa010c76d19be2184a5f85bf225e3d5ca1b8819138a31ec010805119321a1c5d792fb10a21eb49a187fd1f920c840188b8509522ddc8fa86d928d6074400a80770b2a35427abc8610652470264cccdf10c211845d193010eda2ebc97d8c9915f250dc8408819138e27344e28ca1181a31eca8d86cd1eae2d9c2df9587064e3f2440387ad00623844429871f1b7e2e14b0e82312afa015c32390651a1d561e66f8f5716ce008456e88612b0e2a52b0ec76d033e1a4c4298b850f5a00c43fe557da6022e8ca8d8a312af9561e8fa9134a97f3d5c5b351c18b7e47027abc0211ead326666f802115ba3264a5f4d238c8e348aa5fccdf0652008456e88610eda201c3a78e678c162d9a64cc60b2b0d008666f88611052074c64c8b7700422694b0e8f3f16ce01d419386370cb6553c733961f20620f749318b2b297e3292b0fcb672a9e337c3b694370eaa32943ff95d107ba0bec24b40218eda337c43081d32c3e1a1c64c8b77175e4becb1094371c221eb401086d92c473f248fa402190c216f42df85b70eaa01543ff8327064201dc00a81b10041588697d8baf0eda337c43081d32c3e1a1c1948cc1231e40c421781b310aa2cac00a89ed252233742de881924c652fa64cc1d319be21843b68c992c3f1c94840912f198245742c682fb0f953266b0f868703a6337c43088290d32399c5c287ed175e12a44ec89c51f5620641ee8381193250da254c5c90c82586466f8c7b1262214442a82e71fd2186c3d681970afe1544adb94370951587e66f8861134a1fb2b0ed1f51e7d586e188846aa5334a645c24f1f8dae1fa60e588610fd216f48e644a980ae191c65281650c3e1874254857f0a5a29dc78f56198ef22e6ab0bcfab16ed585634f86a1002958060e48132aa9f539caa755e38d4a1a8c00a55d18ffe38243e5512f8e4a44bc84055cf864e47d286fc3ab24c6039c86f8494ab6f2e6c3bd93e0aafb2e6caabc77b156e52e45d1552daa5a06a4939552d818e06a40ac5503864a4702685c7971c411b3668587b90d99011642d8044a9872c0c58d91a1298553761c4938f866612aa9a8c7b918dd1696199838907fa169465252f9887625a28e9c693087e2152883c6db19e232844ac8cc7069620ba879c1d310c23302875c3f51f5540261c68b3307120e4c3d38b03006a2b32377c6ef21d51d163a28da69e2f307c4088dbe9e0b584487991388e33204438c837a9b971d349754d9f8b86025c2c591d2943f07f450f850090970b749b48b471e0a197c42584c11b3e211c6e58b0313f6391629c94a69b970d1c72c8f169b3f212c6e58f04909713045f4815f0f122cf43c1876d0d522c6c79a950310122d0c5998bd1138e33c437a89d1110227145f88c7b139a389c6cc8b1b101a2a5c52b8b4709b6005c9c793bd1c8a2cdc0ce884b1c5a130c6cf91069e6b1ca459f4e85a5f23a148274f1790463c149a8865f13f62c0c9b4885f10b62ccc5a183991e2e2cf439c8bd1138a31ec5f88b3f163631de3d78c769e2f197c97c86991e2d005e4118b4326d23c149a8880d10121994a6e8b3b0982005c4238f3525f2581c6964f358cca211c1ee84c116662cf439c8f59288a402429c83991e69402606594451ed614e479ac9fb1605005e2608b330eda005c5f48b3d1e6a1ce456683a517a2271c67886f5096e4022a6ecf0526a2208ca6e9368a94b1994a5254dd8cca1aa4304945f1eb22b3429c80e917d252929c7cb3b26a23c1432f936929ba11849c75503871a130459954df8b0a0b6c44c4d53865216fc3a78551100e1e0c3c9879b19de354c26f81d10b323f0e7e19601092d530610c8e5a8fab1f4c3ea87410b554fce3dd93f2a973)) (q (ReplayFast.packedGroup 6 0x488433393f70f2e101461f84d129d20afc07983d89d8b3b149c84ed7873a2bfa762c3811dae3b1410d8e549d8b3b141b44ed7830a3b5c10e80770ade15ac86d4ed787020d84762d143020139565988d8d87222bfa3cfcc190f3e53a432f81011d8a4cc4165937b077a2eba29dd1490a75341e0a98c24989f0fa4801436b8062149a0e2cb971f2e2e5c6fa8be306d607145cb436b89f617545d98be31a0e36344e28bf1139a30344e38cdb194233c45da876f0e722e5c5618a3d163220d41b58aff1f6a40bc1ce88090dba417c04d8ed6906b0ff4327883486d72ed43b78ca11632375c5a38ebb171633c43048ae3009e0ebc598939106660dac07a808b04522ebc5d487390dce331c36d803103ee22a4627436b809e1dbc6508b191bae2d1c27d8ebb171633c439c8ac302622ea40188cc702ba1b6c69a84a903ee0dac06f88a925f5363639c8b970c0218245be8ae306da4eea683cbe317662e5c5d08d8d0eda2ebca6993071aea2ea457f8d0719ba2f4c304839d15c60db458c4d078eda341c0188e5509ae1c346ba8bb513be17ac53e868100ea158496b821524ed4b5e96b9155043d49de5e685eb0be229f4028808f00ee13ccadc52198066032287bd27700653986229949b0a724c4a703c4a10a5936365cb8f97174236345da8bb3172e39845c58ebb13be33743038b6d0bd629f43408e07172e2ea45e9860915c62f3458c8707073a43da703c0731c0d39865d08e611b1a436e01887069cc304945d74c7398e61f626c6cb971f2e39845cb4be3976650bca668b6d2c422ed45cb86090c022b8c5be96251742363425b84d317c6458c31b8c230702430490c4c238e722f446118bd897c71ce45ad8b1928822f8c5e88c239012308a6c6c73916b62f3458c944117c62f4440689c7294232840658d8d21b558965ad84d70a1617c45e68ba90c6e032c58c94410e5a52841fa880d19495886a668b6d285e2ed45ad8bb3172e1db43b78ba10c1218045718b7d09ae341c2858bcd0e4a00c431b8b192882479c1fa8ca4ac3f0494080561d81da32aaa17d42f10d23fdc5be8f05175d586e276857b0b02186ab08c6df2c170d04466542fac162d1c5ad886917662e5c58c94412be60f7c3008b7d2c36271c66d8357175e032cb088e591eb22d6cb0d89c719b60f7c1ab80cb0bde17c4a178e5d22860b04a90561b97a62ea2b0cc8d5041126763c48c5d1a52410c41f95af0e9a2672b05cbaf172e21a460b8f9693f31dbc4fc52c7830e060c96385410191582632d81531a9955f657f8b4716320e7468152d7aafa2d1a967c01f2a4145b6165818300ed45ae3e1876305224b5a5e0d26b0f7610f48b6495f89fa1dbc9678da88a9736a45e089d9126218743b78da913b231ec4ef895f10a2215417387b5032e2f6c4a5916b0a9612f4296516ba2d6179c0598dd8ab972e1c3458b929a3b34748e84f638b7213542934f538a2204b2642cf630ed10e168f5878922fe1c1c88284d5099602647a99520808f0fd45d08ba90db62bfc3958203166239b46428903096e32dc60683851b02011c2728522ab73159c28f523f8bde17ac0748be9247d56de4df93e72441561e0758cbaaafb380c58c55578b7a555aab1d14b0f9155760e591ccaaaf19b46fc55218ec61da42c98542a97f3b243e4547d81ba03229cad4291772509c16e939527dd50a686e8ba6a72b20644e28bf10676339463d89c7194233c43078bd91ff61dbcadd882f1bae0fbc9ca8ab314e62ea470587b5095650a44bf5395867613f466387b10db62a0c5618e631806224496488d32ac54a265dc8819138a31eca1393ef05ba36b49ca8819139a389c84f89c518f630344e38ca119e2276c51e8bb5175247ec5ec8ffb0ede1b6c0728e630fa620bc6df9288a86f27344e28c0d18f636044ed947ca81312f437c53ff81c203229e4c729175130a66148fad0c5e18cc2c880149853054c6145357813209049ab505f87f6417c851538988324e0e4ff836099770d9410e8cbb06c546ae06c800723554d4641087b50d22384289bce5d083e397410e913706cd4d3e268870ca26f397410e8679195617a438649d5a27a44dc72e8665106e08744ea870ca26f0dc489b8caaa53318f49a7521d959618245924aa180ea1e745505171960e45063038b0c984f2c045728ac91622309c58b8b191c6245043048fcd27c62c3489f91a0984f2b945888735160208cc5648b0527122a3c5048a4f26aa271c4e689c513a2389c6068c7b17e222043188b0322e22c2c58c8e312282206c239898b27e62c4c6f8918306fa1eb468c80f90d0e26bc6138b0ea2e320744e28c7b160a45c43438d19163145c64e68c0d138a2fc48b880f50e6a08ccb048377102256e439051c9ab721c8a8b8c2332c120df28a0ce3116022c4439a9141101a4f8a8a0c853225f27b466e935488e72c445728b150e622c145888b01271211ca867c64711211ece3d991c8a0cb01dc8fa86cf0aca17aa7e5c2fb281135460e5801499bf180c583402180422eba2fec3ad2c1500860108b5517464c0440d85fd138e27344e28ca1181a31ec66f872500621b345c291d31f9655f266fcd5116ce337c8978b910b7e17f44e88881138a31ec4e68c0d138e206c0108b5517464c043b69065286e420486786cd2afa10fc4fb89bd08d61eb450b50cfa0ca4204a1b8d5116ce) (ReplayFast.packedGroup 6 0x375c15c881f07d620c42ad839b00523ab447888751182244c19a9003017e050404081972b05000e40f83b9000601fc0028a6b18e25632068c11b005232846eb881f07d620c42ad82b9073621d44608d7106a203444898335068e1aa443081d31f62436c7f789591e0e330421788271902077c05f861712de050403f8e3686a3328440f83eb02360b7c66d8335068e29ec1278e9b144e2e4c8678e1d1fde0d44a4850cf85be0d1c6508dd7103e0fac418855b02360ae4014839b19b60cd44b781712921289e16f83471942375c40f83eb1062156c08d82b901a2042c014839b1226336c19a8a271a8221d475688b111e246aca4840d199420fac1dc90cf01fe092c8b380d118e229ac74d40d19942207c1f58829106218e42ea80d115a9459e3078ca1103e0fac867883122ce48cc324860515ad48ce0688ad2a2cf32846eb860f103e0fac418855b02360ae4014839b1226336c19a85d522ce0d5c4b988751d5a22c447891ab01a332846eb881f07d620c42ad811b057200a41cd8cdb066a0e7c068860912dd433e66d8ca1103e0fac4188fb122ce40464b98fef903e0cd41cd811b005232841f588311bae156c86d895905723ab447886a91226336c1ab85dd12de3a6c30b800520053ec608d8ca11bae0ae440f83eb1062156c01482df0736336c2d1839d12e63bb274dc11b1942375c15c881f07d620c42ad802907364a1c8674bff83a657bc157c5b71c12201474d91431fdd046e66d833507d60d6c01382df0736328440f8dd71062156c0b8811b0dce3bb466d833507d60d6c650881f1062178c1574501868e3c1c1c48500855f336c19a83eb06b6207c4898ca11bae0abc1e380b3206e065c217883102e22ffc6dc8347077235cc1c4839f1e0e036445588bb028231c4280cb25163a43cc8b3411b99b60cd41f5835b1942207c4188171004e36e428085dd016e3ec408d80d89f63328440f83eb1062375c2ad839b12260cd445588b1117621d447782af206e2e841e384490c2e0502280ccdb07d636e41cf833519b60fac1ad8db9068e500c650881f07d620c40b88dd70ab6009c1cd8913066a23bc28088751d5a230445888f12356400c320901097ff0b7c1f58cdb17fe36e216fc39b1226336c650881f07d60cd46eb88312066156ca5685d52466191c16f8db906b6009c43a8ead116223c408d91aa85bf48cc4898ca107d61f3440f90331062375c2ad839b0c8e00a475688f105be185c46a94ad0c6e336c19a895903c6092c1278ed71f6148cea5685d51942207c1f588311bae156c819839b19b60d1cab880292466092c1ce830112e61aa44b75233aae232846eb876f103e0fac4189033122648caa56d4cd19421f346eb876f103e40cc1f58831122655c4ac28b7d049e48cea56816724660b7c0ef8a2b11d952b60148ca11bae1dbc40f83eb1062156c819839b12260cd443a8ead21b6230446a88f112b2082416f80bf29595616ab880291942375c3b7881f07d620c42ad90330736244c66d83351c3a3f3c75688bb11d2235416f901106ae0e741048007295b077ca5650119942207c70e83eb1062375c48983350bba033c4ac8141032e4042ab8cca1103e0fac4188dd70ab640cc1cd891319b60cd41a38db906b60e7c013817110ea3ab446088b111e246ac2ee80cf12b240449c8844708923dbcab85011904e32048088f6ea99b328440f83eb0f9a20c46eb855b20660e6c4898cdb066a3eac3238b7d143a298c43a8ead112222c4478824f250e36e41ad839f23554a1e650881f07d620c43238dd70ab60e6c4898335250e5332ac1cf0f104d55f65c38fab16f10b7e40f83eb066a0f0c91982df1e1d533686d8958a9432de43b78b72a85f1d2c8ae52d78c0e2d7a943c6171ef2077c91950db85724a1c0f14c85850e3212808c08102813e5e88285ea8737336c1f583350736032c7cb439b99420e6c8088aa298a31e049f0439b9942380c66d83eb066a0e6c2ee8f9687370e6c19a83eb0c82336c62880cf1f2f1bb41ab4c51903e0cd44ac8ca11bae01ec03c80571226314445f88ed02823dbc9194c51903e0cd44ac805919b60fac46981e31b721bb61c48a9283c71bb40f1439b994219045618dd700f601e402b891319b6207c1f58335073a0e6c1ab88271902033c2ee814112b223046288f6e9d8b191c6524d0b90be3c82611c32110c2074caf7849922864a42454c07500e21a0a3cfcc030a9e15641a985e688c72bfc1c083a309362d6a0f0c1e1172e07143328f9683c32ea45d9873717421b6c39480310c6e2a0c561931d0cbe196c5da8b7d0ede18143018ae316da2cc43cf8b1927224eec1998bd91b32308c4e389cd138a356497d81f708c612dc66d8c0d17e222a40f095948f3f013c10b83ad1a5e0bac00f90668e6f00c439b879f17691cde39b8ba91a162ecc4148ec50c6e07145e9931d138e086465092d70201342e5d988291d8a18dc57f81c514ba4c744e38ca125ae2ebc08094e903ee087416583bd2af91cde39b8b19266e4c7491093068e6f1cdc1a38d0b29422df4a1790db26f5528639b8ff71a174c7432d8861064e1e5c5be88070b7e4a8239bcb5b07ea1cdc5be8601172e19845d48b312b0a30fc57f81f70e6a43c239bcba9166248843338d0b285e30fc5b68aff03ee1cdc878542fa442199cac152d78eda049499a882ca1b7))) (q (q (ReplayFast.packedGroup 6 0x21ac1688ec9088121ae05f8b4715fe041c5d987430f562c6416183bd1052071484894af29c614e493187c905de0bd417d87c700622ea408781f710d625cc5d0958f088125ce0838aff17661eb45d486db197a2cc2435d2631c3230bc5d080770db61dbc0e8960d07023662419d47f1a99209e3b0853924c61d8c08787092b1e07c4220c07701c2052ca0e410795fe0ef416180bf168e2ea439a87ab1632110423181070a7220ca083c07724c6540408380ed06ce2b8c41389270c163cf41104833914e249c8f6482780ee498c0a381c30311110605f8b4715fe2ea439a87ab16320b0c1de83270882118a3d5c003073a3f8a220c075021e498c61783d1811e17ba1dec7ab24420a9c33187371742209c1e893c90c6e0b0c05f8b47175200c44198aff166228f45418ac306760e4411993e3077a32949668c590882110c3bc83ef0b063012419c327279220cc93183a9042e082ca64951e9067209c58c83eb272232923d5c82708c60f42116d053045a33f42c184ec8baf072c36587c12685168e1d595ee88c72df499e86010c0618145cb8b6d19362b8a1e8c737174218dc5d9846317b10b0e413876d024a2e841618637077a0f44231cb3103c236321e8c2770cc2199c98342c3824a2e843b680bf168e209c161827727920f4458c95f30006375c4e389df13b22064686839f17522b8c36d9227119a12dc2eb8f3b16f90f461618277024a2e849e4876d017e2d1c30783d10b461d6429f8463251a4cf48c4446396fa105c19084630c0220645cb838110c23ae2231c32105a62df420b815f104e20a451e8ac3138e27146788ca112262fc42ed882d105e58443288d7707da3ab443a886103a209c447888c1092e118c1448b31085e0cec7fe83788b470b0c1e8933d0c590f467388276858720a40e28caf024a20a40e282c31c8a1eaa161c0bf07a220a40e282cd058610542d183a906ce511499c8541012a4bf4a3f45a385921054901933903964b621e8c12517422ecc39c80bf168e2c6400189c727750ef69e48de8817f02fc41483bd053a114c1ed8e7b2bd6303c3e194a703890ef605f8829077a0f44af5931327b614e43c28633038a4ddc07943d1877a1154946853f0b46290c3b583cb07a230a431a877da4424cf22d1c53f017e04945d088290eb64a3c0e2863517524b4c07986db17f10ef605f8125174220a414f83bd187a1eb42d1928d0f822ecc0e28ba90db62cc465e8aff03c252ba357c20d1b25168e22a9508877b1d6429f950b1df502fe05f877d22aa398422a853f251902fe2d18b7d1fee0ef44c8931d01e602fc3578c28904f20a46ac92fb23ce25cc419882710d6455405f83bd2639209e4148d5925f625cc41991e7137e209c4048a2704ee2ecc5ff8c8308a62cc4946853f295e30f45d481e10f5a2eea513c82923ce4bec6ac8973104e289c5ffd245267a497a513c82923ce4bec0928d5912e620cc13b8809144e2fe49699377053a114c1e94bf98a822ecc9df93050f5a4a3c598862d03c22ea45ddccbd15fd289e07983d9058630ca419d1e70cc220ca1dec405077926fe34e845527d926462a0810f27ce4c724b9c827260d21ae29c924500ee398468389910779209e41491e725f635642d18827038a09dc3338833829a101c61448279052479c97d8d590b46196cb0494af002a114ca188759294d207e1d48c888b4739842d185390a7e491468380148b474554adb4351875a24520b3c1670c8e19147564167906220b41fc87791d59046e191807681a701dc8fa8ce0817f45544df40058f461e5c76f40038006001466d83eb066a3b5c1ab811b15fe3e442d1802905be0e6c650881f1bae3d9c418400580060d1c12580bf000a034ca208fee800b02fc1258003023600a41cd89131942207c1f5833507722e5c6388dd710620ae42ad887521b623044ac807f000a001c0ef94aa81a7000c1a3939105be000c5d9811b03ee336c1f5833506ae032c0b38ba106a22b8c0698b7d0bde1d2c1e3c671187d0d4616f80031766059c5d0874b07d6046c0fb8cdb066a0d5c06588610652209a0b3c00307d6207c08d81f705be2ecc66d833506ae0d4405980cb10c20ca405f839b040a07f40b383c715c6209e0e983af21e62ffc13e948715590f1e19a881f0236000c16f8bb319b60fac1ab8cf1194207dc06880cb06523d5c3a7876d20a220cc571863701a62df48118ba10bea12dc9138ba886a3336c1f5833506ae032c16f80031766244c6508cf1103e0f0c21790f315c6034c5be83511eae408c3b68ba110662ea431b8d85244d0d4621790f301a22b8a0b3c24b150600a4678872500621d2c3a78b8b17422db45d4886b1eca36245fc40d18c162db205fc00319b6328440f83eb068e20c49c88972800702fc650881f07d6000c4188cdb068e3c2407f8fb1202102fe650881f07d6000c4188cdb049602fc5dd8972817f32840018dd7103e0fac418855b02360ae4014839b12260cd443a90db1182256403f8449086a296c74d8005000e55da03fcca1103e0fac418811b1226209c64081df0c2e0012001c4611226336c650881f07d60cd441883510006193c0b38973078610bc28040039942375c40f83eb1062156c08d82b900520e6c489833510ea3ab446088f101a203fc12590db12b2000c74d8005000e077c1e083c708920502002c11b1942) (ReplayFast.packedGroup 6 0x2a2c3a58861065234145dd8abf10361fa43cb87a323ea07448958a9f06622a8c553860b000a2a1a5f5c9c7138a328463d8eaf1ad626f25e5c7df0db11fa6430809f15160ca403f8229152611048ae8e09100e1eb43e387e9152e0cec2228dba97771e4c645945c86632a9c04f8a8b0e9601fc3018605153e2a1c5578a9b1b222a3c56180a180fe08a454980a108760cc44964aaf86521544555c2f900812a9e555809f15161d2c3008aa30c0e478454f4a4389ae29f2376c66d1f0d178e42a8857101a3aca050ca930882028c050843b08d50e6e89b85f309b242fc1b342618652178a083c21b06c101fe5618261152e01e403d805900fa015c02d8f6115261104222807f153654c4413892d125236bc63d8e4d0e2a276a03fc261152e01e403d805900fa015c02d8f61020e2a7c03f8aa314862aec04f8a8b06521814376407f813e2a2c549844514862aec3a788230676110403e807b00f2016c02b8059144e370439486db104e206454d89c7138a0ca4653895918f62afc03f89db151e1eb455b92ed0f0a3a22083c07900f6016403e805700b63d845498733158611145538107104e2a6a083c39b151e2a4c5218abb0e66110404f8a8b07524bb477b8819138a31ec4ed87ad156e3a642af81070be10e6e549844514862aec3998441104e206454d89c707362afc6538aa78c062a8a23bcf571aa61e64645426184c210bc5498441013e2a2c03e807b00f2016c02b805908ee2a8c30086030c0a2aac54f8a871ec22b0c5218abb227e1d3c2df8beb157e17dc8e18a9b2a62209c49689290e5236bc63d8aaf137a364438a911f151d11de130842f00fa01ec03c805b00ae01647b0847715362a9c54f8733104d2a9e04f8a8b00fa01ec03c805b00ae01645138dc10e52209e5498441104d11de03c807b00b201f402b805b1ec2098404f8a8b08a6115400a8ac314862aec1948aa71556218434f85b70d9e11dc8e1866d150e4bb43058a9f144e4acc3a78f57021250b413e4aa7813e2a2c19486070c122a7c376ca870bc70ebc81d42618882027c54580a300fa01ec03c805b0142015c02c826117763d845618a431576178c49689ed08d62a6c55b86ed1546329c55f881b137a21543d686870aa2352c5538aaa8ddb028405184411586178c496846b153618043028aab0dda2a1a2f1cbbb013e2a2c5618a4315761d3c54984410142240466e88190e522abc8f08aa30c0218145558a87227e36443768abf151e2a6c40d83f519b2178c2ca4a438882028c0528a4297772a7c5dd860715552a9e64e8aa697772a7c549844100fa01ec03c805b00ae0164561860b150e3d8439986ed1536209e9eb8cd32a611bb6220809f15161bb48798abf1576206c63f42619526110404f8a8b014601f403d807900b6015c0528059158610ec54d8bbb04c22a7c303860b15562a1c8798f61157653fc3d7882697772a4c561843b1536110404f8a8b014601f403d807900b6015c0528059154618043028aab150e43cc7b08abb14871ebc396882798ea2f4a130ca93158610ec54d8441013e2a2c03e807b00f2016c02b8059144e37041308abf194e2aec5e88739139a389c4138f6084c3016402d807900f601f402b809f1516289c6e08a93158610ec54d8a431556182454383af1ec213f41308aba9487016402d807900f601f402b809f1516289c6e08a93158610ec54d8ce325da3d8427e8abb21e63d5caf59506944f1d348f04973829201da43fd27901d24a02376c85f0812495caf58842888325cc22086ed151d110643f8440937f18dc2b78e13158126ee3a58d04932303ac6f6821724f121fe43f897395360e34549487f8702027c545887f153e182c3018a8715462a4c1c48a8f020e458cae2866d183521fe04f8a8b15260e241c98a8f006a2a1a435d1bf225520ce3438c9a904f028c05287af0fad027e04f83911525027e03c807b00b201f402b805b1ec21cd443f807900f6016403e805700b63d84051809f0e6a48aa357c68b27f9118e26485ea820f180c305810688832aac300860915460db454343bd873a177a1c2d1eb077a4cc43c4870722fe0e142af93ad1cba27ea1decf4d13750b0e1608e5a820f2a8c0758a8681c3451c18740bf820e0b0c05f8b4701c22c6400189c7077a579c1078100877b02fc5a380e11632000c4e395e7058604041de82c3017e2d1c0708b190006271c083810f105245fc29c8441176607142318077029632ba231c21917424e445e84441858602fc8bf8539077a280c5a380e11632000c4e38107065211040388219059645ac5d0801527924d7c71e8bcb1031110616183bd021e01dc22085ef08c5110607180db18c10bd69ad8b9681c3041c16183bd021e02fc17a80e1042e45fc29c92ed00ee052c43540e1877a0b0c17a8a03020e0ea4087882908820714419928d293614e493183692992038403b4441820e0ea4220841506c11106161810705ea02fc22091ec85eb041c1d482c3077a20a410682f500620ca413e81f30ed2110629c92ed08c50bd610681c5088252bc17a44418d5e105460342f5a8863b24946410785860ef405f8b4710522bfc0838bb3038a1d0c3d58b1900620bd441395b108822e82435d33d0c5d11069ca928885eb041c05f82c3077a20a40e28b4715fe2ecc3a187ab163252bc3e482ef05ea043ca71853924c6)) (q (ReplayFast.packedGroup 6 0x540406e84d509e6209c25a454b80ae00dc32085c910361dbc2a5441780720e441d581d306da1fa420b8b2c8fd300e43e688450d0e0e4459883ab007a2cbc0e980350fd20f7493185b90db218dc435d4891bdd1fa63f489ff25aa12549cc81b32266162c34d88a90db121160e9803507561b5c4d285b924c64e0a413c53716551fa624d82c925a914360e98417882e44aa250c8a925a900e601a83ab00722bbc3008af303a600f457e850d22562bec57f84a10d322bdc36884fd0b722bd4294d26325d1128601a803915de180457981d30a1a2bfc895803d0756128436885b924c614a49748af48a532bec57e84fd15ed128601a8af115ce00e4577860115e62bfc01e8afd0d0e128401a803915de1804579803d15fa074c286912b15f62bfc578903524261a1c350869f002a1fa41d5849105de0ba457c80150fd2207457385290eda281c6f5452987a61d9c57485291266379a3f4c81d085e0bec179885513d632844ab882d0c362be43b685290ecd1e7e0e983ab0da62114765869f0b720054931930e8a1b00d457f8035075600e4577860115e6105c57d803d15fa143432e931d15ee498c27e8af5043a0d82286c03515ce00e4577860115e600f457e881b0756105c31b8af1115214343cf89d9105a54dc57a836106c6540410a856b0ac2541406e479f806a2b9c01c8aef0c022bcc01e8afd0756105c57d8af10a1a22a463d879f0f4e00d401e8afd10360eac20b81d30fd2214c2178491065a0bbc1748e7b15f11fa601a83ab082e281c57d479f98f62b9c50389da8a1b206c31b83dd24c6100c8a18fab0ac22ba44ec833b088a357c48883c10f5a3eec57c44a187ba100c7d592df15d1105e2df91c31846585201ec1d3006a0eac42f886b271100ee3d689da807303ac986926309a617c201bca73150600ec01c8a53006e29ec413879f133e0e241c683910726243c5278a5b1496291c8db803514ae297ca7a860314c500de5298037148e0e4c01e8a4b0e6a299a01ec3930fd229bc533873314be1d2c8f0860514c500de529803714d600f41c4838d0722293c52d8a4b006a105a01ec03b007a316453786010c0e298c52f825b8e92478201bca53094200ec01c825b006e1c9439987350e52297c5258a6f009e1434486837d1b5e27b453b87811a521ff48c28a7e921b10bc21d90f314b5143652983810712372c5274037894200ec01c8037121a27348db8a5710320e041c4838d0722293c52d8a4b080634da01bc4a1007600dc01e8cb7181a33f43918a7714de1eb43c088030ffa0bfc3a58a4b0722097212dca53094200ec01b803d0b3a16f42df8a5f0e662a2c65b8947181a2a1c2868cfd0c0612dc53b8a6f14c61e045e691f50e1a293c6c381f70712096c5254a8b94a600ec01c890d139a46dc52b93d71032296c1c4839103a649145278cb114952a1e3998037007a251c2868603096e17ac53148458d424ad23f4c03d00763162250c03b0072128452787e9150e21145378a83104e1e7c4cf890f1516292c4dc8a57236e294a545c39114a521163f484a1149e211454387e910be29fc27e8a82950f1fa42508a4f14f62184422ca6b0c021824531836d148d105e3038a5e820f0ea4083874b0436105c61f47e994b600ec01e87e9108a31623f4ca5b108a29bc52987e914c612845278a670e4a1cd4525860529ae291a533c03b007220644e689c5181a2fc4905951a8fd3296c01d8039007a299c62c8a6f0fd227145f88a53233a10ec5414a6794b621161c68a528fd3206439287330fd1128654184a10712294a413c03b007a1cb4a4e44a18942296c3cf8a7b10c229ac41389c517e2362a413c03d0076316453788190c02181c3928a630fd3478452f479f807600f439687af20822f4a250c4a114d600f401d839918b229bc5298d8b1212243c66d89d127ae486c53b872514f61e0442d870914fe07dc73644a1807a00ec1cc8c5914de1184354886714a6362c19989091b5e336c4f68d310c0229dc5338a630cca3a12214cc15053e10a2220c8a504323972198c33d26c905de2508f0a814b015c34886931032271c65091d11f560aec32085c912ae257440e8bdb12960294030816f02ca179c7038620814b015c45e85c912ae25743cf40a387762152050cb37168a3eac59c409f909629e44128b8880ff1c943838bb880fb0a7c14b814f028a01ee29b807680f30254aea405b8e9e457202cd4791b51015e02c805b00f201ec03e80570142370403f8729156501fe02c805b00f201ec03e805727c2110440c89c517e201fc1148a93013e2a5c7378ac2813f029454d805900b601e403d807d00ae02846e0844100fe08a47b092cd0f5a0bc40518abb103227145f88a93013e2a2c198842f21c60ddc7618333080e2a3c1ec817718390cc602c805b00f201ec03e805701423704220807f04523d8496687ad1df650c412440a5888201fc11482f11032274444089c517e22a4c72691f7104e211454b40a3888220644e68c0d1566016402d807900f601f402b80a11b8201fc1148cfb1585028603f844100fa01ec03c805b00ae01640508abb01463d843968ab717a62734713909f0f5a0bc43b140a395661db40508abb0882028c052872d18e62f4a050c07d00f601e402d805700b2314456183311536027c545874b014242b4547433195862a9c1988aa3013e) (q (ReplayFast.packedGroup 6 0x14a41b68039006a1894343848f0642124421782fb0cfe1fc693880768cff0b740389149277e381431989390e0242049c046258d0a498c1d583632a024ce46e2453b86da1a8c29d95008b8b0bf401d82ad24c60dac342836d014600e401a83ab0216007c0ed914f09c21474312867d0cfe1712342c1050d4a17fa33fc5b50b1a33522e2c5c5002a249c19087f1093519f616e9081103227145f88c7b138e2d040918bae8c4b341c29495e3002a16d488b436b814600e401a83ab0216139427980310912453c14c8d070c490a6616e8298855b00ec17e80a3007200d41d5810b00ea0ab4431848f25aa100c16e836b09ca13cc14c84890062453a244c0dd082f00cc097436b80e617fc9f891651bc90ab603a83ab006216ec15684031a0e14a431295e30a3a15aca8b42ad85ba16ec01880a3007200d41d5810b055a04bc1b5851d09ca13cc87b829886d701cc8b2855f0ad618ca156c5bb0062042c9b0829909ca14742af856b28890a6602b8037210220644e389cd138a303463d8bf11b020a6419d89db1bce111409184ab0b0a001c78a4299967e2cf48368ae88247015c01b89130676276c6f384451e8e43f425585851e2a021c05c88f1055900ee17e80a3007200d41d581cd038e105c01882990246139427984f5002a0c84244812701ba453c8408819139a27146068c7b1b0219f42dd836b0ada249c400803b168119f6931865780ee08441b0448987564f0c0e380310532073401a83ab09ea005419083630bee4d84526848912b644ec317412380620a640e383ab02460c8432b85bb0a4a1474093856d100e12241b14657839a0db41d592630d0a01dc1b181270a464cdc21394448a4317fc08e83628533071c31282990247578c00a85b502450a6620183ab08a63eb41e9828f053a0a648b7836301e6049c2904625880613cc27a801508a63eb41e9829901e5048e2ff80310246149220bc3ab05fa105c24781cd06da00c433f836324c61354a0b8a3f0e0d123eaf1868705fa218c0e2836d00720eac24782dd273e27b466e92bf1031123e2019292882f0db41d58127023a00c420b8a1b09e603748a7867e882f00c42ff911709e60dac06e914f21a10bf60518039006a0eac20c867d1a4a18940e681c71a7e049c08e80310cae233c2ff8361002a139464f84172b3e11fc2478cf721020f4c17e46578bee286a312c3ab1a7e349420c80a300720eac073862506c2105c32b8847126618b4166919e8caf10641d58361006a039c20b8cf71a4a4e2460c8837058a084424880dd085e13cc5fd85ff210203d440c89c518f62fc45d793b91c751896692841910520eac32b95e312662fa460c862506324bd4248467d88320db4486867d083200d41d58d3f06c2049c08e89a509ea233c77e858b0a3e1c0c3a949a58cfa0eac69f811d08320d840e381cd006a0db405180390d4e00542ff8ee509ca13cc23f848f2b3e037410a81f12102456417ec2fd10321eb4a1b467d8cfa00d41d59389106e24cc3b68419007234fc1b080e7059a32aca80919f0ada15a40fb92f321024c044fa881909ca271c4e689c519e2303463d86f71b0256f49fe467d806a0db420c83ab108e34fc1b080e70cfa159c2b58561134a538c5c88039006a01fca71881925e627344e28c0d18f627d427284f301ba08546c08eeb27f927d628e8753042a12d406e49a589ea147428f811f119e1d4c10a8e8b01b9267e06e8362857b0ba415e494794f220c2499c41924023832486c85d24023b92422d1e717162ed45be8bb3174219045ec482785120f261e083c902ca404a3d3c42f109e3e54248452988a60f4c1748490814714a40518699014614a464d87a681472c8c4998057104e2cbc43588450072243465283dd261a2c842e48819138a31ec4e38957194228341a384610d0e186c30e8b310146565a499cb230a52209c597886b0756211401c890d194a0f7498681d3006a24cc454894723862cb45ec84c7164d251e2df86c925a924ce01b8057121a14a40e98827165e21ac01c83ab108a2064506912b222a2cb42dc8bd916622c9c6d992db163524364138b2f121a2c8c320836d1641243629481d30c6e44ac34c87a68a53209c294863722c64daa294c827165e21ac01c8845194a0f74294486b90362cc2422c03515ce1cd459445298a522c92413c419261a2c84300803d16491fa610880dc8a534c34823441799563e9a01cc36d00720e44a3681d30fd2105c9868eb524c5105e3f480390722105c430852916461e9e0e9854b24c600f426393ee8a9716e432e86d08a5314a401c83911642105c430803d165e2cc432086910d264fbc01b80570fd200e41c8841710c22cb43a1803d165e2cc440d86a9141a00d427d84c707ba498c20188310a921e9c4ef89e113b236947138c7b12222ca48f887af10f2021c5ed90531f8a25544788c030b5604e43eb82511bfa400a263c1d307560d841b1821d042a0374a8084c709e616e425a85610da114a601c83911642105c430803d165e2cc4294854b164514a63f480390722105c4308b2d007a2cbc59883ab16524fbc01887af229e209c31b91150b7214a2413cdef07ba2cac1b189f501b9152e5968a0d0a951fa601c8391082e2184596803d165e2cc4506868706da2c8434c8b230a9719042a58b270fd20f7443547e987560d841b1821d042a) (ReplayFast.packedGroup 6 0x5492008c0570021211602b80371ac91fe602b803725911fc601b80571e551fae02b8037145d1fa601b90d6860700dc02b83028fc700dc02b8fa88f4f015c903479f80ae00dc6d9475b80ae47ea3a9c057006e239a380c057245d1a1602b922c8cff00dc02b91a48cfb00dc02b8f0c8cf700dc7bc465780ae451231cc0372259189601b8f888bef015c7ba45c580ae41a2054c03700ae02a22c5c0571b91152e01b8fe68a7700dc71b4529806e3762291c03700ae40e2290c0572091147602b896e8a2f00dc815450f806e015c78a400d806e0032263c03710dd128601b8872891f00dc43643bb806e015c5ed436b806e015c44e436980ae00dc44c432d806e015c43c4319806e015c4494087806e015c04342fd80ae21d2162c0571d59019602b8064855b015c448429980ae300a0d3c0571ae1054601b80571245049e02b8bde823f2bdc57a84fd15f502963c8809081471da43b582770eb657f43e040a18806549a04fd4b11e5a2bd2046d1550ac24b3a01ece0b175100ee3a7851c80730eac01d850d007a074c1b6803500721a64018854b24c6131c1b58dc306c60d8408f89ff0a4645dca544039875600ec286803d03a60db401c8035011a100c09391e7013e18dc45486bf098e42043a98845211e20644e28c7b0142452c1968491085e115442980150f5a514c82a40a1a102054204fc03b007a0eac286808d0806479c0e9836d007200d405085b905fa00bc36888190d0e1a7c4e389c5002a31ec229809f09222e2c5da945b22f20af4af640a1807600f41d5850d011a100c8f383b903a60db401c803525b642044228cc51032271c4e689c51942389c6068c7b013e44542ce80a10146214ca1480a518fe257c5cc40a5806e420451a8afb170e2e945ce926b0149028e84087a7109e3c9c5ce40a188060eac42a842f0fe2544c1e9409f8d0e1a8434f931710aa005414e8bfc811b00ec01e836d014600e401a810b055a498c046809f103227145f880a1098e2114a138299282a3d1a093c03d03a60db401a83ab09421e7a050c6bd0d861e7a04fd26303a600d41d587252102453c24484cb27ee1fc2046c03b03a600d41d5809f0e4a420418c808c813f00e4051836d007600f404f81a7055a498c01a83ab103202841628687222a22a43f840a19032271c65081a7194a55f40509179024e346a156c03b007a027c0e9836d014600e401a83ab0b72069c15686d10d0e0bf440c89c5058a31ec652939f22f10bf684084d501190b164e389c512ae31ec9cf8aff17162d1c5d4945b22f2187419d83bb27c50ab601c80a306da00ec01e809f03a616e40d38075006a0eac08586370ad6023465283dd25aa488c2638753264e0a620d3cbb1168a2e9c5da8127888a31fa046c7252102453c28e84f3091100ee1b6803905fa00ec04683dd08060b740d3808d24c600d401c80a306da0bf401d8403024e4d841b692be824f0f7409341a78c7232949b841278c72420440c89c71942251c0508b8916f62e9c5cf833b0b922094788408d87560d84046807505fa00d41d581a7044213544cf84f3096a4d842ae851f06c6049c43189fe834f07dc046836d05fa00ec01c8035075608540f882ad23fe17dc840868723ce20644e28c7b058a069c3a9848f0b76548a0d3c5230a3a049c2dd81a6858b20644e38cf1096e15b42af876926024bda0e3c1c7020a04ba156c3ab06c607c410a82fd03b6007c046807300760db40518039006a0eac08582c524e60f64156829909ca1482156c10b0cfa0a6427285ff023e419c3a982ad0f0a4f4a162c10b020a549c29485fe82a32eb499f8de8811b00ec1d581510a2e02340e386a71dfa049c1b1408d8a2e00ec1d5808d025e039c1b08077058a0afc1088491091206cc0ac853b0d4d023628b850f0076054417e836d0cf600d41d581050d4e3bf42c5811f0a3a0da42e28077011a06248a784cb018d17161d58369007601c416282bf2a5a124429dc3d9263d145e287803b02a20db401c8035075614842ff810506c60d84a8080e7023e07dc15f82cd043a0b14a968523210212441ec84b7084e206422f92f52611143e0a882fd014600e401a83ab09ca13cc27a850f039a01dc1b187e906c1143e1d5810b0912453c14c850f020a0054229849509220c84431450f825e039c32b4319a29e132c244408d811a08820a8c319039a01dc392803b05fa00e401a83ab23ce20644e28c7b02a20714431850f0d0e21542178361058a124a287c5210a1e1c043a9415185fa071c01d80a3007200d41d5810b0e920c9c0a884930a2e1a9c00a852108a614a627282988a2f13d42908361059a463a0a8c3270e9200e41b6872505fa20644e28c7b138e00ec8f381c7014600d41d5810b0fd611fc3f181510a421a1c353859106c20afc3b393010a2e0f4c5a045178676379ca2d895882a31f8c3a484e509ea0a6400a8151051e519a18cc2fd075614a427984f50a2e12240998135020a039c00a807706320844248849b27321fac43145298e4a00ec17e836d014600e401a83ab1032271463d8bf10a5217fc07a836306c2540407382bf059a0874162952d0ea6124424d83d9085e1f8c1bc87632ae514a61d58687091f479c0d382ad085e215498342ad892a1fe424841a7838a218c0d38854807700c41d5803b055a498c17e836b0d0a1714244853b002a))))) (q (q (q (ReplayFast.packedGroup 6 0x22926a6cfaf007d352e5908c471a7f10ec4d74d37a3a63db41b44d25861657fa68fc0b106f10be614e926e85ef00542db869f2385091e00e8032848b091412382f705f23bea68dc00d1161343e01580270bcd24c63458c7b126221541738df30c3a065c5034d0b8282341e45e83ba99c734048894cd59de215946cf4cc1829e0f52657d1d305ce0eea644cc89038108be3db822f1b75327e3f486f899130c644644c45898a1be24aac5ab00ca2552551c7a31c41293e2b5855f0c591a9e47583ba8a7b033c06a8a4e89ef2d5c1c68b2c890f0eaca6c447f88fe1064685932e84e73e6c13995ca88f310646858f21194e121c27b92f11cba0a5c92e95f108f2292469f44f79e421e245f4878f1dee03b497684791ed233dc8ac44878cca38340a68c2888ff342c65381c71aad0afe827927f191509ce3d78d1e83e73c648f741c79e42342c54d827303e6397433b866510760afc0e38c44857f0a5c9f38c932a4214f4ab142739e422a6c68582bf25e2102472e86770cca31c414b827301be00cc1e9847f08f204ba139c4c909e612c42f882731546388c28f42bf993e342c15f8c8916862ce45a38b3b10421a2c58d9009167e1ebc70841f39e422a6c68588470bde4bc41ee80cb057e071c18094c2838f0ebc79081c7108e17ac2f784871916133426c855f01be1da48bf81f30ea209f20e3c3af1912342c79086791cba19dc638883b0646071c2f480df096213dc00a86a72692526c52c91dd023a17fa27bc1051c7a06cc5dd85fe896313dc74741c786460ebc2f881c702b6486426884b10ed245fc3a882f104f9327e1dc8c891a16327c1d7804f18962fa46578cc099a7037c0198130998338346708c8a995f19dc6388273195e17c409884c9006532be06f84f31bc5327e6858300989703a46254c898cca49a4a2f8e0d0a72322a15fc7251772342c3c491eb0e0e13642688c8b294a548482782bf1cb9321e0658d8498eb19e46774c738cee39743329241246e51d2638c6771cba199414a92ce982b0e7460a4c518e9e16ec2934c4b875e528a619c7291ed517f602783ad006a17f48b14c1d809e0eb42fed0210bf9306616288f8982b1cfc1018c868fcf0fd41ae90a306aa032c37c880d096e1f9a608c68b1645301e50d846a980b47a45b74c039a422e125ffc4c117092ff69a185b70b7a557400a4bfb80ea0c9c14b92cf25952fe63da83ba97bf369c8538fb497bb36ac4294bdb889642625ddc4b309ee538a561c36b11b608ea55ecabd09b24bb255fca1b034d2aee64595e8956f5664a2e4ab38f322122553c1b323512a8e87086a688831d342858a431956110254fc3ad25552a6e41b945117d12a5e8da80c8952710648814a55a7324e4a39dd5390e762952548c0eb075a086c1b245c1a79a4094ad085c0951f45f4523479589b21e52545cd311b6a43ba543c03302592a0e0768ff900ed29feb03870c94f71cd45764a798e92229253bc4d71aea260a4e0c9c1163129ce00f822094df1ebc4e689c51c4e31ec8a387d28f2b1e543874a6187120ccc3dc87bb13be27646d78cdd18f6206430494dd0e2a1c441b5808b11f622dc05d80fc914f07fc1fd90f08bf7083440f4515a2a23eb20abc15709e63be20ebc1730a39011e0238153012a578c317951d0cc64d4ca154047808e075c2a088a724420a5c9f382cf21c10a8e8408de884cb00844164101825e04b413283b0808f054c2fd862f0cca040453090b308aa0a8c14b8079058e0b2c8a183dd2c1206bc21786630c6e025404b88670ec61eb402381f5045200c4a5f82f7229a40942ff8515050a0e045358ac128dd29ae5d092cd1751011e15181530bf6298414b862f2166115403c91430ec61eb4332810108160b1c16583dd035e10bc31b80950192037c86a8031049242443ed8c271b2a2b040238b5a8bf70a8c0d981b1289a29ac45342a3812e46440d9944d02a65252080c153012e17ec15190b307b6488453088a7036229ac2a28a910ac607c40804a6b82a60f548598539272e4b1c03b42a3854623945fd810f052e4882151c01f0bf6054c15145fb94d617c40a981b314c206bc2fd93e509a22394a7480c894d7054c0d9862f14c217a401893f694cf03cc3194a6389420daa52fc3f3291d296e7538b7494af31345f88f1691cf25ac4ef89ed0c3a186c6f388e694a70e0c3f58daf1121293e24781a6949b0da40d34331a3ea33e403b416785fe49142494037806e0cc202bc05702cd292e02b90da948f015c7764a41806e015c97c4a3f80ae4b72037c03700ae01ba3d9c03700ae1eca51bc057276528be02b80372089286e02b803729bd281e01b80571a1d27d602b8037297126be01b8057255d269602b80371db1267e01b8057146d093602b824c869300dc02b8348930f015c520497f80ae371a4b7c03700ae30424b4c03700ae2f724adc03700ae26ba4a3c057006e261a499c057006e25a2493c0371af5248e01b8057219900fe01b8057007d243601b80571fe9239e02b959688b3015c22c4161806e015c0b048cf80ae4d721c5c057006e0e2a454c0571f9d227602b8edc9133015c7c1489380ae4caa448c03700ae4b9a43cc03700ae312a212c037084902ae02b8037015521d602b912090e700dc94d419580ae06521a2c03700ae0d12437c057006e25fa111c03700ae088a436c057006e) (ReplayFast.packedGroup 6 0x21ba1dfcb2317162ffc6428bd3138a31ec27e8b811e460efc59c4bff97fe2e221cacb3917e231ec1ca833b21f90cc6336807506624f742f54d798c162d7a642cdc5190a35e46e38b6f16460e4c4c88ad4995b32b41e84dd786be17ba6e5c1d30dda498c9864dc7990a360c6d38b4c9af335e46e2caf107222c8a6bccb7f1f262dfc96b8c8516fe17f40b04d0b8db61b344fa4c1d983a458a642cb0b18ef0e245914c6f865257ba45fcd7906d51ace044833d06ed12ee3968c76877f0efc56a94f51b062dba1dfc60b0c0a2d7c5b784d72b8a4a04a878b8485c32f4c4e38ca10e5a28843d78da92162154c0eb41618c122b520a0c46107720504afb8b8a82830b844e38cdb1ae607dc0018b8907320cd41ef835713a222044e28bf1139a30344898cf102c20ee4755846908ce3d3c57886b3060a20249b484bb170247ac3c490430e4a1d345c18b5f028232141df414182d206340598141118222f418c87b318dd12ee0b483df066a28840fe87391a163c3c1df818d0166050445f88c11176128417e898709761bd2685c7390732288447888ed11d20b144c386f50976128405888c716451ace1ef839905c227444408469066a271c66d835702d23aac6b989130782520c9ce42e182c2486c5c1416197160ee40f984612bee089c70d83df07323d54665825502c211a212ac3df066a24b4495890112260d5c1e0939d05c2066405981631a1505865c583b908c257dc0f982271996386c1ef839913ee1acc0b0892b08ce0b6c037416187be0cd466d891306ae0f049ce811905c20582113c3df066a0e644f689eb13e6240466e8913110235cc1ab881907824e742348eab08ce09540b482d5031a02cc11346b38d663712643cc8716dd371659c83df0732371c40c86010c0e2dbc5af8dcb1b8a23f26e5c33506ae032c8118dc997021ca45c14dc7967227146e2cc7b1eaa2e2a4afc2b9148d249e37184a0910b2e2c4e28c7b1052479c5f8833321fa53745a68b83138e328470e89cd181a32dc51086030c0a249c5788735114e08cc4c58369110a23cc0d3804d22024172493c9c518f62e2c41491e717e2537419990fd0c0201bc217860515aa2dfc0e9860316be2e0c4e38ca11c3a336c510824b075e3a54879890501ea2e1c065808b2202257c8198359046e249a557ca211032180c3928b5f17061cb45c38b8b1646370c5a68aaf04c1370e52089011b5e33642ec88909b67369c40c872520522bc402783ad17064bac3948b809b4f0e345914d838c061814658cb5f00722b52643c60515a904ae1d780db02553156590860515952f7e1d49210949717ac2f784d301c601da4b5c64512d512e625c86f4946f3fac065902292fb17bc2f580e909b25392131c2632b0125ae40e896b13be25f2517cc550cf510de11c843706ed28ae4e88881138a2fc421c920d08d127e63e787b30323119c0c8846c92eb20a48f3493d96de194c3288ca114422564525882e924f28ac15648e38c0a2dba462c60316dd1dce2db85bd10c24c949318cb1034a0744556959a8e77271463d843b19964fcc35c93e30ddf0dac19f88b701f91ae61d18735046620645f9919c8cb30fe49ba4025804a00a412f464b853223122f2c1c108d90e5e1d38fbe85bf271c16f879f16150e5656a8b390726111419d8c3900dd07a61c68333138e336c1ab89d1110227145f88eab21120e5c15680b103d108061c6843b013a1aac68c409d93e62204835402384960d1c23090810d72092c840809d0ab61db401187cd1732080c1ca8637145a177c32c89c7174e33c43778b75275617945c7885b10920f7485182008bcb080c3258a370bca28ba377c84707ba428c1ae8c870df119661ca85df138e336c67882030c6e28b41fa877b06aa428c1ae833706721be40658171124612dc2fa8b74813b008c31b8b9904960d1c230809d0cb21ae666d93a68cb3080c1ca90a3205d02765cc83dd07ea2e9c817809d2601008e5cc8203072a092c5168ba50e760c3432c86b90aa620644e389cd13a233c466d8cb7110251cc8f2825f004605cc032893d0ee640bc7da88110dba142437784c48ee7092c1ca82030aa620644e38cdb13a222046789473139a32dc8f2802313f21dca011c46100451dce3b69057174d1ae65d28b99072a1ae466d89c717a11ae635c8659174a0c345cc824b0e76080c1ca86370ee61f645ef89b5096e343437b88110dde0d647c28b748ee7080c1ca824b0c6e11843b6876f0ab61dcc5d38975136a238c8f2884707ba008e011892692eb0c341018395049618dc23087d71b4e1db42ad87731032273465b91e51fbe366c493ca2d1c5e0d740168169047e236c15646b9974a2e641ca892d19ba2f4232cc333072a0d1c31b8ba5061a092c51687431efe271c4e689d119e2336c71388811e96249c5cc820313f230546ee8ba707ba19646c18da68cb305c42a986b900ca069c4ba86592756179464f4927868e2e943a1824b1efe274444086371746249c7bb843b1751249e1ee83f5209e2e9a35cc6b908da05cc4934dab86663eca6cfc08711f136663a484d70b7e362c293821900a1363665580e90be1362e8fa850a9b0b490482794c123d535ee1d78e9c9aef16fc8958d71a4ca396a6b5c329206135964e28bf118f6271c737822b02451fce24887f309293566430874b065251248ae4d538432)) (q (ReplayFast.packedGroup 6 0x2e0424985330b46271c0018b3908f6218433983d30d8a0a7414b85b70b7a005476980768d8b1ff440183290ea919ce0608b0b05da00bc5c383cd1712124c2998b5f0b46271c650897508f623bc67888610d5228843b68277105e20b40e8849706522bc4101809b1faa075a299c49308f600bc5c383cd1712321443082ed01822c2c2df855115e2080c33989c7139a000c65b8b39170a1b14299849705fe09645c18233164514ce0178b870b7e21840e881cb04ee00547e480770a663a62362c861064239fc6e393428ce703041de8b0a892700bc5c3873d0e7e2d7c2a88af088f70f345c4802f170e0304585847b0b7a491459c8003138e124c2d1cc851031124e0178b8708f616fc5af82ed0e8e2bc423ed0f31bb911ee1ee802f170e218423d876d228611f45c0943f0f4511f60178b8705da11f457890f30aa235e456a447d879a2e244ba8c8501822c2c39f8203214a512a23dc3dd005e2e1c1e68b8912ea321443087fd10061c942428ca50c6e1b621e6c2ed005e2e1c23d886109260f3423e86c50fea125a1e6c493005e2e1c43083cc892700bc5c38861191619cc2de879910e2200a23dc86108f6322c33985bd0f321b54242880288f7218423d847d19de1fd4758447d8b7a21848de8abb0ff653ba23dc8611ae2212426f8cee805f2e1401784c1171100be0608b0b144220a45c28b8b23ce168c4e382df1942336c59c847b206600ba23dcc8502be0ff4418882f1c3a05c43b6876f16de0d745c081f70e1a1234ae3402f970a20a423e82ed01822c2c51091e30b46271c4e689c505be32847138c7b17e22ce477d847b0eda1d843b1829d092600bc41883dd0aef0f5403ec29d052e01f400a853323b625ca017ca210eea069c4bb82991052478c3548637005e021434a82e6805f0eec2b9802f0029124ea6e8b2288f7328441491e308c21aa4417882d08f60b8641491e3190a288442889bd05c20a642498951010a451c3ea42e1990a19441708b828927067c0d3829906d223d4312857724aa038223ec0c1161611f45c485a309261b245c585a3190a16742308b8309fa1ebc3968b8121621db45c287610b0e15742a1825716de221459145a3990a166e5e98b8289272e0c5c5847d1712030451082df16722734713859d05da1ebc39687d10fae1db417f8b850ec21d8c2ae8297248a3ac403b447d85da2e2c2498ad508fa166c64586050ce615942f58b6e8b37217c36e849703a21b2c03b88490f222e1223ec7cd0b3a03045858b230712423423e44938f9a167424982ed075e166c08d449381822c2c591838910be0bb4741840913ba11f49a2411b90be322c7b9849303a2046a2cdc5690aba1d845c242ed81822c2c63b82ec877f217c33786751cb619cc20d946285db10bc0608b0b0d522e2c1df8b8923ce0bb42cd8b870b6e16c45918b391c82000c48489eb29ba43f4037459b97160efc2d142ed900a0efc8f38b8b085e0bb42cd480597160efc8f3842f10c2166e24a8b8688e312ac03742ed97160efc5c491e705da10bc0608b0b0d5220143928819138a31ec5f889bd16460ccc2558ce500dd0efe1df84710b352ffe5f48b8488e3217c64584710ce61b621dfcb8b085e030458583bf16460ccc2d88b3903e6166c1ee8c8b0b7a16e45c38b5f0e823dac40c89c7138a244c63d8bf11cd612ac84d8ccb2112058c68390128dbb19cc2b488488b63114ca85459b90be300a1dfc85f0b62322c60142ed9716166c8468b8b077e0bb45c385a3885e479c24acc7f17050bb617680c116160ca42db85bf0ff61fd4578801516be46f422a87470929166e1df859d05da0304585847d065216dc2df87fb0fea2bc400a809f237a115424acb890f562ce223ec2ff170e4f6440c89cd1c4e1f5c23dc7af17050efe1df82ed2c290f366b895d310910efe23d847d0dad03065c58b23077e2e1c64280c113da337440c8d8316de409c5788dcb15aa182c5af95c51eae0e863d18dc886fb0ca41d48492818303043d689db1672100c5ff83bf170e25d4429842f10c2050c1be81cb15aa0eac24a437d97fe0efc5c3897501821eb4428868710c2182c5af85bf0742050e3e08b8481830df41df8b8717fe25d464283cd1032271c650859b184a168c56a80c10b7e35e2060cbff190a0f3440c89c5077e2e1c4ba86a9138e328461285a3072a0ee456a846126861db46f48eaf018256d45c040c182e633c41a38a211bc607dc15b887507fe398c48c880f10221b7c36e88bb091e050c07b943d0181378e6248b82984b0f74931882f0b7a1db49a1459b9bc60efc5c383290b360154190832717fe32141e68819138a21844ba86a90b6e16f400a926300ee072c86f8395028a30926f1c3bf170e0c84b0a859b16be470c6eec60b15a9376e3bc82988b370efc5c38321064e21842df96150dae07440e58077002a2e1429984f50b35376613b8b84879b0efc1e68b8686fb2ffc1df8b87089a26f43d6837d079b0f341948773a04e2bc21e6c725077e2e1c43088051bb63a349318b5f0b461d1c029877315e10df65ff83bf170e25d42268855033a26f43d6818b190a20644e28bf11e8e0df459c8229170a376400a8453053a0f326eccbff077e2e1c4ba844d10aa02640ce8c851e8e2ce4201837d137a1eb44308b8304662bc4194827117fa371e0e88276877f0efc5c14dc59c5a) (q (ReplayFast.packedGroup 6 0x33744998b0b137a1eb415283951b521db45c285ef23ea03b403b8ec30b7a023c29b8bd50ae10e560178b4d07ee2dbc8fa86a91442075c2a48e7100ed0a960178b4d08760e340608b5f0d522884152839487430e8440c42a5938e27441528ca1110245f44174155805e2d3421d838d01822d7c3548a211672055419d83e5074220644e382a51942244c81b4675805e2d3435f83e50cea2ce235fc6bf0c6e01c41538975005e2d3421d838d01822d7c5b786a914421b245c087a3054a2064392860b0bde53a412b80df15a90a964e38df119420a9428e46c98e7a20644e38df1194214743bc882e8ceb00bc33a46c3852e1b06ad587628d7f25d40178b4d01822d7c0aa83950ceb0f745c29477052e56aa1cac38d074232920aac02f169a0e340608b5f16de1aa459c814107ca32e45858ca513b21cf4813839517022a4457840c196de03040178b4d14422e0c591838d0ce62e1c0aa8b89171656a433a89c7138a274466e8ca118f6220449989bd16162e143d686bf0c6e47d465c947716711afe01780c102aa2e242df8b4d09261b440db846907ca2ce40ba8ec28ceb2064394902717022bc42858a430f46155c8fa4673805e2e2c2eecb4d16460e342cdcbd3138a2fc463d84ba88c7118c52545578e9a354a249c46307a111f61969058828748fc06f40c18d0e00bc5c5814323c6030423e89c518f656a442a447d990a11f2060c143171232145c591e3005e2d34b0a80c10d0e124c3928b232b5234644f689eb13e6343466e8ca11102166c1fc83f707ea2c2c1d08b5f1b662b54302902715e2155c18f876d09bd155e5b786a9144220b431b851d0a16155c5c092271705166e41784670eda0bfc26fc7ff0d862002249c143190a2e2c01786872b520e721dfcd5b16150bb68c388188287050c0178b4d05da2c2c0a0913f16710bb66ad814396462e2c0178b4d08761a1c1768143138a31ec0498b8287431ccc5c1439da3c638a2060cb8b005e56a45c286870f5a215c4f68cdd01822e0a16fc3f5135e0ccc8254143805e4f5c5a640c1990a2f4c5c387c32c2900be0608b0b005e1eb40a18b8705be1a1c5c5841b073a217c35f8b8923c632144288e1113da1d0c3a093d919ba2bc45af850b16de18145578ad4873b0e740a18b8b05be1a1c01787ad2c2a0bbc1768499092e0e0470881f30812479a1cec143171600bc16f86870f5a030458581d30d822b541cf82ed1c2207cc45191e685db0bb45c342df85be2e2a170c7751c590b7e0a183a117122e1c17091e30eee1dd416f8b83190a050c5c3802f0f5a0304585846114421cb463f8bd31c2232940cf89cd138a0ff47138c0d18f60a640d388f51646112c31283690fae262c11980e085bf0e741d08b8905c203040a18b870ede2e045c282df0eea1ddc3548a210c6e0efc2ea851d04ae057c2428075250112169db9520877f0e845c491e305c20efc642814308fb166c5c343bf82862e1c3ba877714422dbc32981a7105603045858c85138e336c1df83570bba2dbc0608b0b190a336c1ab80cf06aa28844ac893d03f2123c3708b82877f0304585833316450b7e6428b8714422ce416f859a8743217c1d081d315aa18147988b6e8743217c1ce814301820e8492b8e8287430e8433783bf190d0e8642f86d2873b0304585876d05c22e2442f83a108fa0e741cf8af115aa074c1df86d287431db41708b89074207445ff447d8eda0b845c4814310324f645f28caa87431db41708b8910be050c5c3802f0f5a273471383a10daa16743e889dd27b10e8633a8bfe85c3050c5c3802f0f5a030458584610d520b84176c72d17050b8640d8c851bd220644e389cd138a32847138c7b206620bc1fe82e0828700bc0a187df08fa2e241d0863705da137c6ec42ed8d0e2e2c017814308fa2e241d0863712ea321443087ad17960bb4708447d8fbe1f84430879919de322c33a81d1092e1b5420dc2fb0366166400a43a192ea321401781430fbe1f843b688611bd20bb436c95910dae450c7e142ed828607441d0414382862d7c7ab8af1204e106c31b82ed1712050c5af8f570b7e21840608b0b08fa271c65080031672121464391f517160c9c2028da9100e1d245fd8020890b0bb45c4897501822c2c0a18b5f1eae2bc41ce802f0f5a326c3438e11171511f60608b0b02862d7c7ab8f7115e1106e20d82ed171225d40608b0b02862d7c7ab8af1073a16fc430802f0f5a2e2ca7d86ce8837050c5af8f570ee50bb60a18b5f0b7e21841768ecb15aa329c47142ed82862d7c430802f0cde396c5b7841b064e181456a81d31936124c24b414385da19cc5c486c905da050c27d87550ce62e244308849157616f440384851f0d050e23e82ed0ce62e2443086c91092102401782fb02864f4436246c98cde23120a1c02f0396050a362c86111362aea339cb810e7a00bc3d686a9190a25d45c588191c2227344e28c0d18f62e0c4de819f0e7a1b6c03486cd10dd0bb61768b848aef0ca44dd449385f6585223dcf47187203dc09343cd866643f2176c861005e1eb40608b0b11961f045c48b8b23ce2e0c0e58c850e66206470889c70d0e000c78f8b38805f030458582ed005e2e1c1e68b8908f6124c6ac8af1170a1e045c187350b46271c0018b3919060f4c2bb87608a6716fc3a487fc89272e140608b0b079a2e24176802f170e) (ReplayFast.packedGroup 6 0xc4468943c5805e2dfc3038b5f0c022dbc81383c488cb02a45a68399005e2dfc300881916de181c8138b5f078b2bc42208dc8873b00bc5bf8161078a2ce45c5802f16fe02a45a6810b16460e74207830313aa12545c08af1111a271463d8c0108c902d605a8d1e873b00bc5bf8f93005e2dfc0548b4d171656a4591838d02160f1459c9163179a15ac8a8849515e2409c2d1839d0d1e119639d8b82878b02a45a68da70b8a2e240548b4d005e2dfc0a08b0b17161804303860916de2d7c56a85fd22c62bc489b8b81111a359459142a9886a18e423288bd05320aa41e2400799960cec09180070a1d192e21a809d0d563d522e2c0a9169a2e2c21a802f16fe32141f28fd710aa02748d345a78e86097a24ac0eb270d12160758160877f211c1d0c3d3052e39721cac33909410c0e0178c04815302a45c142bf8d1e583c42841f1a1d20f22054c02f16fe3e4c0548b89170a329c0f8802f16fe071c0b042b18e3e1c8c37084ec82130c644bd40b1856a0c3a054c1f1161600bc5bf8829190a02a459c82dd066a000c1f58601138e2dbc2d181090c0e1ca431b8b5f146e2e02054c02f105207c45858b7f144202c45b78b8b23ce02a408489c7139a27146508c0d18f635046f982b1170223bc4fa8c3716450ac60588b6f015200bc5bf86070a162d7a084c02f16fe168c303872916be142c5c040a98c6e02c45b780a9170e07c45858b231052479c5c5802f16fe0ac461b89ed19ba0422158c02f16fe181c5af8109005e2dfc51089c7139a27146508c0d18f6350441688311be61db41fd8e2113ea2e02058c02f23d102a60178b7f1f2602a43d78b8a815302a412581f1161632140178bd3138a31ec4e68e27138e336c650872d08c22dfc05882d905620afc41a876d0ede2e046ba92d6856340cc1fd82b122d10b662d38ff2857f288444e82d9137a2e2a058c72d005e2dfc3e9872f0eda1dbc5af8d75170102a61dc8af1164607c45858c85005e2f4c4e28bf1139a30344e38cdb0e5a11845bf8a21066608cc05488a706ee0dec5c28b81033602340a88eb7197a202437085a506061db43ba82ad094202bc05884d11f3d0a962259192850f100c1b3836307520882139c3d90ece052413b41f1805e2dfc30386091961024e33c8c72811b02342178b83005e2dfc5c581f1053e024c5c491e70212271c4e28ca118f626f498d87ad0ec61db43558da8821332140178b7f1032181c392872907422d7a049c1f1012609cc5c04093970607c414389c518f627346068c17053e2e2c046842f005e12145c3809310d2275c343845508f2071c27281090bfd0a1e0f88b8316460e541398b810e522062139c08d0f1231c495285ea83e32e2c046842f17062ce415f8b810e5207c45c4827313da33741524273970602342178b8b16720afc5c081f1171207cc017885510a609cc653845683e31ca40178b7f144220a4642839d10321a3c34689c7139a27146508c0d18f64054325408d970600bc5bf8a21011a2e0439481f11712321440c89c7139a27146508c0d18f62e2c8f38df3050e2c2c1df8b391e66443480a89f4877f2e2c77d829f0f5a4444ad489bc850f1ca46428819138a31ec0178b7f1be6273460689c71942288447780031a822ce44fa868f263507c61df89c518f607c45c58b83164612145c38f23050e2ce2242c78318e21da43b185931f2d0efe5c1808d17021ca4152c3bf10310a1e77d8c83272e4244209927283e32e2c5c1808d17021ca414381f1053e2ce40f982951cba0a945a68ca7170e0efc80f8c7e877f0e5459142a5971600bc2308141161644e44348783108e0f741528381074a0d940758ad4854b10d40178b7f1032271c4e2891318f60f047aa833b1821023600f82bf16723bec14f8c83272e0f740bc927321861214848808d00ea13641528ee10dca2c2c0fb872521e22c8a15fcb8b1e320efc5c48d5d057e31c410a89fb09b2410a15fcb8b1e320efc5c48d5d18e22c2c0a082bf16990efe5c18c85092a271c40c87250e660efa24acc85170600bc5bf8a211942000c58584951032271463d8bf1221a37cc8f883690b8a2e1c3c08cf515e226ac591464b99423ccc4fa449597061c9481387290e4e2bc4ae68b80877f47845af43a1a3c22e021cac38d07260e441c48b4d15aa2bc45858419041a121a017c02f0ce62e0a060c1f7042e2fbc72d9180805f2c8c5c3839516162e2c6ad8b8912ea03043018b5f005e2d343028ad51b66274444089c517e231ec1c686a9087634645c193f300de27dc0ce846b0d72467417f8af104520eb481d4395805e2d345c3814116720e5489f8b88872b00bc5a6838d018228845c58dc3170503060608b8a854b454426c870d06be17ca060c0c1164505a64b4872082ab0c347da82031c4a1d12060c02f169a05541c680c117022f444e28c7b17e212ec5c1410d938a2fc46be833313a222044e38cdb07ba490423483571456152408681690c9503060608b5f02aa1d040178b4d08760e345b78a21054a2c2c0a0833310322ce44e38cdd19b624cc5c48d67170a1e2482783dd24820d5426c8c0a854b05540178b4d08760e34152881b09290a960608b5f16de2e246ea8ddc82ab00bc5a68b8702aa2e2489f8b3902820efa0aac02f169a2dbc0608b5f071a2e1c33a91f512ea05541d089c7194210ec4e28c7b1442)))) (q (q (ReplayFast.packedGroup 6 0x6403a93bf0836552c8d6838927dd04965cf881b1741040699e8cc5103609ca018c2dd008e054c00c93bf0f8215049f3876d0a5e18b4128881b174202fc9e481e11752163499940198a820b740238153029a01dc00c862d149e15bc5db84b50f822eea00cc2dd008e053403b852f0a82007c0a988090c4e043c3b6856d1d16006414e876b0062106c3e382ef0202206c1398b7b02ae17d41e99379044a533c7a883af04f904062a08077021e15b47458019053a1dac20d8bb5267a02fc0ab8266808f0b740238541192a1664319881b0efa32542a08506808f0b740238fad07aa0f648d78297185232cc0d981af0c6a268c0644047808e0b74080881b017e04948a8840d0a7210a45db8a66824b0b740238101103602fc1ee8b19036210a45468187024a21ac0d28ba103ee4f2487841b185ba011c080881b017e2254129826f26da4f6c40d8b1916b60f74406886b058e01dc0c180c901ea06c400a829d07b610bc6be8909121e336c4e88355277607dc9e4961f17410b1e14b82cf0ec509be080881b16320b7405f825307ba203418187370d9242cc5d080cb085e4f24064881901ea27145f8908910d5094e080881b04a602fca2042538202206c16e840302232d6c1c68b308203094c5ac8ea104a6011c16e810108164544206853908520442129c04705ba10149228539187a04462cb8a6682032d6458b83dd008e0b7470f8b2f020204442148a8d030e04945cf81a503ee43c43948ba6834b0b749cb9359199a18ba088c111019203d46be8daf125a11a408c803315c1044616e880d1ed60d5c47e8cdb17e224ac1bb908908ce11a411480f504a606dc0888afd15c204bc096826f05ca0322080c18321524de41e58762808f0b7440687ad0d7e14e429f875f0eb20f6c1ec9349085e16c47e5841b07ba454400a8047034a2ef431781870606171c16381010192032c364881b16f6180c5b587c904921f6c6ca46c98e6e2c645d093c91ed504065de82dd125e53f4114810110361cdc535410196f618140808ae08d7f18d416e841b07b60a74af146ab874a2b8a2ccc2dd0a82325431985970a0f141c9df4597a63a48849b845078b320a5c9f382cf07ae438417d801884a30b740a686290a0e03cc29782511d323eda128c2dd0a0e03cc314815304a2006417d949b0ade450caa4458d9012271c4e68cf1181a1bd425b92c284a30b7428380f30a5e054c3e094c517621eb45cf8629029a20242cb8ba70062291425b856b00ee4f9c16482cd0eda1bd44c68c2119e231344e689b30e3e20643e982290702094413e8afc8a0f18a416e8153029a2ed4404829f187a1da43d687c10eda15bc8a18125176201dcaa48b9f298a0b34a7e898f04522ab42c68ba7006233ec4cc8da519e226d437a87d1096e141c9c5452f82a605342a088e52832526c03b852f002909ce5da8601294e3452121cbcd0ad612546f6926722a248120eccb5b16a62d5c58e8b592c06206c63f925b177a502c6c88a91200105065988bb50d562ecc6538b5b15c60e340ec8ba104862c641998279138e336c13980cb01d230541ac835719de2bfc0fb83dd108e39740a08bae84e72ed43558bb30bde31d41394279a7922062139cbb50bde39747ac85f12bca2eba121c1d9174244fc6539163179a103c24a80eb0126199433b8e5d0cf212dcad98ee9266633dca45899703ee271cad580790fba33c40ac91050df209cc6ff41d9a27e2e5c3c98e211be9053e3c98e21194e44fc2f785f10cee19e42688093006603240a781d9025e04b412182792ab11aae5718bb50f9a2cc43648b1906664e443558ba10d7e34b49be866f019603a43928f6b1956366a364d4f51baa2f8a355cb190e721f345718bb506661aac33786bf97c6071c5d746ab8bde032c0748f6b212a2eba2d1d1371085148e49689ed221611ac66591d3191109b613689fe88cb16642c686d0878b15bc67c439d8ec22f5429b95a68607061c2164161a2a250920a1c02700520d72053c879070611b499683f1149900364e28c7b001a233436d8ba9296e3272006c9d11102271463d89c719b6172433d85cf0ba223dc263800d1162050c5a38b5b07be029c1ab81bd037603620a1c68b193a2144a5b87b9195e148c599414188220a5c18140a99cba118a046c1430bdd00be0178b7f01522d341ce8809101a168c5c48161161605041cc84651672271c97986010c0e18241e28b6f16be2b5460b808d10d22a6c7108b811826080c578874f0ceb12a406f80332a8203240d081d8890b0e6487f4303864a0b420f9c203205e30541aa816f130d06ae5f78d7f12450586181802f16fe12142d18b8902c2397433b8679073a07cc979899729160a5c5f481ab02b254820b0c02f16fe458c0b0439b8be60e6c26c870513f5168e4ba839d8cea02a45a6839d1616168c5c483f5171600bc5bf8201164519d60178b7f073a2c2c2d18b8901522d345c58d69164619d45308b82813b214c04e8ac08ceb0e7458580a9169a168c5c483f5171600bc5bf8b232b52080456046738f021d8c7108761205a4aea2eec5591131171605d850e8b472e0c0178b7f0c1202a45a68b8b073a2c2c23289c518f630042d18af10e762c8a2d1c02f16fe02a45a68b8b138a31ec60093f31be60da447989d11102271c66d839d16160e641258b232b5217741998d191d56) (ReplayFast.packedGroup 6 0x16cc522801d1e0e013c5de8d4303a60e0408d81051652005418e826c82373c1c5de8381148a007414085b9023616cc0278d43255209049f7850700650a0646b8a45003a3c1c0278bbd1a86074c1c093910502147c18e824109322ca4019885f2606141e27985068a3f585402781d3026a445436b818510be09249f795cd125d0a06594804f03a604d413683230a264c0c3a68f630a4a0a042938077041e12bc06d451390be396c36c426d850612643a6885f260500761c08f07009e2ef40e981351a8606bc59485130bf2149428f801d27221d3434f961526062ab418e885f258a09b22fccf07177a0e042dc85b3002a0c749c88aad04db0a0c13d874d22da4c0c42f826c803b013c88a85250a3e06142f4874d003a266a289cf07009e0e045de81d31a8606bc59484f309ea17e40198015155a0c7485093910506083c289930310be1b5a522c8d71e0e2ef44518c9b11be2a9c130479990ba0ca4898879919de322c6bd4a37829a00ba510c65b0a15280e1a38f06858f00645d38bb1058e32320d1d61509f2170c00a81a30bfd27fe04795c51c320a34940431f8e960c7c3ff49d581e618ba212d60b0849274e03a80710d05270e27c887d269e17c410e8d00937f197433080768aef21842bb438f80920e3c12e49bb90c21a748d949b58cbe0dc24d9c5bf1c2926be05985e69347498c2de91c2896712cc5e749998d0e18ba4c7c33303ee074c2f585f123ea032c8058359085e23f45f88c1e931b07443694215979a13445e691630ad6183c9d7817b042a011a4bfc36306ce086c1db412b899616bc0e6812a908348f44208669248125ee268870692e719ac4b9497789ae17aca8a8a7d226e49dc03a860e8b8313649ea8703043a17024bad34f011d11be23791949117222c66449738cd201da49ec6a50d460052491c841107e19a464541ad835a056a487c62d246a00ba47bcf991272500431741bb8cf60ab20dcc1bb03722932472c9d31721238e2768941128a131c11a832c898b181c26247978f2e34ac55147979b32362c3cb8a78919f1c1c386874d147523163fc93e285bb2c34300860705b9228e46b90f31e0d226e2608b12912b17248658faa91270ebc24d8183025d20763e985550fad1cae0e786610da10c5632d862c81c3038418a405d80be0172116c72b0459015e40e805680030cdc00040bd902602f2446d4412b2902fe54680be8d0301c4a0c460f8c1e1a02341c60f0d05006e307801a8c67183c93941598c1e05622a3c60f0a8d150e307854282b7183c0ad402f8c6600ba316c62d005d18be317802e81e703cc017414b829600ba331c663005d199e333802e8cd719ac01746298c5200ba315c62b005d051e0a3802e829b0534017415382a600ba332c665005d14d629a802e8cd319a401746a58d4a00ba34ec69d005d1a6e34d802e8d331a6401746618cc200ba32fc65f005d197632e802e8cb7196c017453f8a7e00ba351c6a3005d14c6298802e8a83150401745398a7200ba442c8290032350243bc829003220c2438c82900322f62435c829003235a240dc7cd177109362b389be80bb01741264025804a224a04ec81b013920f621d8a52845b002c1164835875a34ba000c00112fd0dce6268372817b203405e43cd87120f32402c821195d08be225822e8feb455c66a47e19012417a3efd36928691f564108d368f9301ccaab47b9903a4a623bec85b198510c616784308ee70064a5d4759803253aa008c0111a7d1d167748d808a7b1d2caac439ba26e0e6a1cbc747072d1406013853c82ef15640bb43998732140203cd52700f11cee41091d28e6f217c8df47318e9a4392274c73109d11c9e01589228e4300a446746dd80ea522a1c1c38319b11b2604a93568d7f450cb09447790be11da31ac74d256d189e1d48c1a8beb114ca5a45c78e4a1c9a03ec29f00f9166633b8ce083c70ae40f145978f1a563a2c6c4fb2a9d14be41e80188a0f132c7d1442d9692106e3038b4e879f31ec64e43cb8c6a00ba177c74f0e9a46b216ecb091c422c1a163cb1707322d62087d3b9021e2e6a139c72d0e3d09be411885483cb079443b40478066011a133cb3f18b22cf2129ccf104a317ac25b922684874f8c58d4225841a524a05ec61b0c42066405e41e1846e3adc62c85830f7d06c640c81a58e5239e20abc13f0c3d04961219162821f4b345d14019a66a00648f34101896e36c205fc76300fa1d82023c0db019100c6406838d17ea4f5a00cc2dd008e054c00c80f3053e00c43b58e7b151a303c29f85b108b900c616e8047003203cc14f80bf0c5200c43b440bf85ba011c0a987c102020064079881b017e07140a6810f295e1d6400a862d1d920bec1668c83085a375c99e4101808e0b7400c80f302a60534128810111ca043a080c04704a20b740a987c1003203cc0a6810f0eb218b49458c83059e0244080410f9386280c03b801526de3b22018c2dd008e054c00c80f304a2450c40d8c83017e34ca00cc03100320b74023852f024a4f245da8541029a189c0878277038a02fc9bb8b5b053a1dac5d487ad079e1db42a08809139a163460680770e3a15b462f401985ba011c29781250a820534404881b04a2043c3b682771502531400c89c7139a33c460686f5096e12d427289d7174d006616e80470a5e0534128810f04ee531400f93db1032)) (q (ReplayFast.packedGroup 6 0xbbe04c801d07123f3458c4099902e076c783801d07120a141778099161a181c5328a272359026617781db050a3c1c00e8389162e235c5de838103a60c7c04c8a650a1646b204cc381177a3c1c00e838903b60a1458b88d703a60c7c1778cb5003213ec18e96150ace026218fcb1923ea0c8c18f431d91ae2ef40e981990da216743b2876f1626500c43f82570bde01d406f829506390c7e31b91f51abe2b04581842f080a124204cc8d7177a074c00e83891632076c1428b170702026431b91f51abe17d4581409983b600741c48b19050a2c5c27d88d7177a074c1778cb500320e0404c807510fe500c3b7882f0eca27642ce8c7b19521b4204cc2d30132282403b85c3054e17d436891a116061a1c34c84451bce357ca1c86470c8a27ac0d3891311d239ac1e08f6f0c2e2162177c1db050a3c1c00e838916322c5c00c819911ae2ef41c0832903de2914451886103a657bc21786ed248a2b044de863713d657642f586d3194210acb0a882f05820bec18f8021207e1d9a0f7cf07177a0ca400e838911ae2c343038a650e9e098404acc4b0952414402081ef012a00cc06f92ac850b2ef46538a4a80b7141c02d41db803a0e241428b1711c22ef4300889b161902c62d480b10e5d04d646b8bbd1e0e00741c488e10702180c53281d3120a3a54123813503b646b2142c8d7177a00741c4811b161a074c7838829050a23841c0860314ca3a544828247235a0bbc1ccc1db02690a16470801d07123d6c4708a450731066646b801d1e0e2ef41c081990ad20ca41428a65071216245868861083a1a7c3cc45899e0e2ef446b856903320e0419482850b111b1637a86fd0dbe0adc390469f83a61bb42b38076825f0ca4677885d025d0a16027874f12e20b3414245f98f6e0c3a2d9c3c51915144e0e985130f4115a60cc801d071246b42d9938c8a27217c20e87a50ad2144a2d9c5b31e0e00741c48bbd17d2312c47084c11eb506260a691af0312036c2a0802e8b6700741c48a65228216cc00e838911362ef22d9c01d071246b40ccd38d0332238400e838911ae3c1c5de90c31896299430385671619066678388d703322ef41c085d5271a430c0e6860314ca1d3409ac04f1d7a16cc09a8015048e060cac945b3820a3af228fc04f0e9a149a20ec323059e40c20ccc41d0b12066446b851f083b007446b8389161a10740cc856780e23b7a20ec381177a3c1c00e8389161a235c0e988e1271a430c0ed83998c0629920edc04f0e9a16cc4828efd1d450666861938c825f10746bd401d96620074532860703b62cbc7838199025e2cb45de83291602235c1c08b2507322184af78577085e491458d800313d626f43d6942f0f024e320edcf07025e2cb45de8329003a299458088d70702181c592839903a61b14af7412f803a2994a068b31025e076c5978567291226f22c9c077029a18ba2b3c1db165e235c5de81d3003a29940cc8b011e0e0e044f580030c062c6c59082af10fe29642d8938d0d02164c24641db977a076c0cc412f83322ef4097873103b7232c9c6412f803a2994a068b2f003210bc3e6812f03b5111e4df835b8a7e1a6c31641db91ae2ef40e98199003a29945808f070702180c590887f272201d452c92451636000c4f5939e825f235c5de81d3165e0064217801d14ca1f340cc86e716020e7c783824b07021a1c0cf860316424e4443f82a700ea086452c83dd248a0b3c16091a116364d3c223938d1b0e0c7431b865b0bd2380c348812f13be276404383190066240448888d511e222c40ed820920063f041ad431d8da2170c2c384650ecd0abe20284072501066646b8bbd0e62074c0cc8f07055e217c8188323063a396c2b342af855e4fba15ac68f0d1a213442787d7056a451c6cf80e0855f007453288d7070206645de8f07065257bca06426d8a7218b20ccd4031602235c7838bbd07ba0abc34f8b2d06522ca436d85f9164a0e640e98861085e4e443628019165e09b431b824d10622b0492289d90f76468458d8c7b1222233413783c303321864037426d90c2074c580826d0d0e4922136c42f10aa159c4f5845304d91b164308c8b083a102467795f90b7a4c7c94895dd0d891e6630188e08d3f0abc00e87cd0ea10abe15793ef003a29945de8c8b0d3e57e4a06469f803a299446b8bbd0c06181c5908b250bd6074c42f92c4855f007453288d7177a3c1c1578799191616f4a0642af9e0e2ef41948b0111ae0e0400c8b2f0bf22c941cc81d310c20abc21785b127222c6c34f800313d6535442a47318bf22c9234fc3dd0c6e1cdc8a18b2f28c21ffa2fcc01d0b13181c5324567ac2a1b4a28bc9f70a2d0a0620e85ae803b159c14088d7003a2c947838bbd0b12500c3a691e10235162659286e727de322c30085991641159e14088d7003a2c945de8589039a159c9f7869f11ae007408d8b248acf235c783804f177a18d43a6873100ee149c2b3850b02351626140858927de17e446b8f07009e2ef41c08ebd026a293c123c92f048d293e1408a4b91ae2ef434fc1c7271916262fc88d71e0e013c5de83810e9a1cc4ac98ebd0b124aa22fcc8d7003a2c9428fcf07177a312c08d4281977a3c1c46b8381003a1d3c130804f06520a140f782808a0f09843a7832915550a06592804f0c022c842548cd284db000c58d411b8c02238200ecb310502) (q (ReplayFast.packedGroup 6 0x536c2ff95fb1329068e064801d0cde0b3469680cb0bd613640d183dd030649048d0936909b6539439293551ed6271458c8c7b0fdd068e16680c91a5a3d440d184db26d203248d08d2d01960074aa6912f0fde2c645ad8ce7168d068e33785eb09b2095caba87dd1f5a068a166c0c9003a19bcab48d2d019617ac1668b13108e0f74aa342cd9cca338a0eac0c9021f19bc69686991ea218ba064c0c9217e19dc8b1810e835b2e5c21a8b3a834b2ecc21a8b42821f032485f8599021d06867b28126821f355c06490bf0b3203240878045217e1e3c33b879d0842103c0ea8d2c821f032485f8599021e355a0adc8a30bdd043e06490bf083e1e94064840f26d2136c85f86770f3a0f743d095690bd615945d782cd0fde1a1c4f986d1110206dc9d040c9834a043c24a80eb06ce3c142d1866f0cca397433c867710d208442f88905099200cc06481ad02b617fc0d08f52834b168c89b8e5d113612542d18f05106e31c4047849d226e199433787a110d2212454281a509b620644e389c519e231ec5f88d1111c232749ad45a3909a12522a3c9e90df912563d088290a8e042c0758d2d092a2a242d18cf703ee24bc33285f1096e25c45c88a45174205048dd8bf304f129168409301262a32724b8c42f22b2136a497d1630a8f151c69685a3125e226c72e492f8a8e17ba421c7291741205e0178f990c5d151e08788170b46210c332892f0f42151c5d7839b13da337440c85b5834a2a122a3c5e90cca16640498a492476023c3a784f31e8a16d42a384b4925f168c3d08be317724ee43908b909087205c07687b790861edc423481781da043c2cc80770cde124c5d78817104223dc55b810f20fa2ebc26d8bb9225e1fba47bc29328ea01e431948178cde17ac2cc80770d32228ca3a862d1d9a4acc49c45a38b46205c43448cb814a2f8a451c90f11ee17aa3c8c80d10261882087c10f1cba232c3c88f05226e19dc33c86650cde21a445180eb120a2f3481f917f1511241692e82970dba01e43ee81590a861f22470c4db172e302456b8b25167652f45c78ccb067611ea465c10f0cde52ca451c10f0cde355a44dc36704220d9c10b949e821f2134087439babea1f7a166cb411c6a3d545aa42c9ac3a0e6a087c89b175e458c4518ab700a61e8442383c50e3e0b34164923b0ea209fc114810e914734b4076924a9137458c6ab484d9ce238323ced0bf081e1e7426c8a7f0be511966568076883f107c21080d283ab581c2f58cad207e1d84a5f909103aa1192424c78318e23c1441d8e5d01de48ec524949e902f1e4c89b89fb0736211c039807506be3b823e4c7c124491ede67788688f4b216c3e447a1a4b6499c5e34799883e2a7a3b2c38d28351cc60e986ec8e4320843458e10816b02d406c471f8f4a031a2afce771ed5031e03b8e5d0bde060c42340a5993a199438f80a51916102400b88550d0e18b42af85ea814b327438f80a510aa1c8400b80c726c516460178c3507ad031e33288471c1a1e3c0a68a370b2216c4aba40a5993a199442386870c5a18bc05280c70e6232ac0a680170fdd1cc633284b3a09a18b2063c6651c1a413c66b40a58cca211c317862d014a158c25987ef0eda20244068017029a142c2f580770bfe17bc5dc84b709920b3407a8ecd018e0484a7e90c1003a08a4a9a4721993a1994317885510ae005c0a68e0d27711c7e3328869059e1a1c42a8017217a17aa167c83f10860b3c316862f18623bfa34fc53f0c5905d62db8ec3187a0a7c0ba84070b2242e436a427d8cba26fc93183270f0e175c24d427b84f609f43a780528d2b493c04746298a721da22d4c14d0b3e3b0c079459f8a821d822c4ccff1d6e1394273848f015e15045ea84b48ad3112c3dd823917b9046e3a5811a8acf000c8dc44478a72538a215d5df082d107602791231d79105e14b93e70b6218a49a343898a7e16c218fceb7063e1b84250431f9d6e1c7c38e823912d10c7633d859f09410c3e52c887e85e72f6c428862510a50bbe1918405052e3fb2142c1d3041616c4142840514b10a160e989bf048e14e4922818900ed091ea4d80150d3a18b2105c53f0d02111a040c8f512f20c3c04081ef810a1a520ccd4150e4504d63db8bf8823725ec72380df082d026642f903110920c8c72d401d81320f74783801d0712066446b8bbd070207bc08d91ad026a23843008603161a29940e9885f1d2a24144248185048d04d600e838903de046c14291ac82373c1c00e838911ae2ef410582ef00ee046c62580e914ca181c93c8b0c823700741c4811b1e0e07bc09a411ba71a082c1778077003a0e2404c83dd177a232c8278b0d0cf2046a177d38d041600741c4809907ba2ef417788cb209e2c3472e811a85df3c1c00e838903de0bbc09ac8e10c02180c5868a650e9a04d2177c01d07123c1c1058a2709b229942f5860723ea2c32105cf07003a0e240f7809907ba066446b8bbd07020c8c31a821914ca0b449c6820b052e180c4708285269e037c30382ef03a62c32177c49b09220bcc22f81af24ea218a0f7cf07003a0e2404c83dd0702235c5de83292bde2c3408d8f0701320f741c088d7177a0ca4af781ee83b71d84a3b853900ed026600e83891632076c04c82ef03de3f32177c1db11ae0264783801d07120bbc5898bbd06521eb41c081d32bde1bb4aec8f8f00ed) (ReplayFast.packedGroup 6 0x1f34064801b177a28945cb8c09171e554c40c89c7138a274466e8cdb18f62fc44408f6d0e764fcc04388f9164a0684199843b27c6148c755831085ab00340fa87930cca211c93f924084f3003413c81f58192006c0068be310d207d47ae913d144e4e6a13cc7930192006c16e41f58192006c5de800d0dce17545f188691eba44f49b48b41086a07d419a83df049e2e4446589ed13d627cc4808913110235cc1ab8eab0c124e741e08a5f03be082405988d5116603620fac0c9003645c20d6c825027610ca0d4c3350cf61fc44768c4f0559050630384ec8213042434b40c58bd619dc73a408d87e6261a006c141011a2e8406495f328822c645a38b5b07be006c13c89c719b60d5c0658d7303fa12145f187cd26f6092c5cb8a3d0bde1994412800c811b0504064801b177a023406281a916a20efc4f68cdd03ea20620d4c0c90036050404680c5035a20845de85d50352107c4f689eb13e6240466e89131102206430481a3066a10d41ef8d73273a2efc1ab83c105aa3f047ed88aa883f032400d8141011a03141dfc8211c9106b65de8b0f138227b466e91cb103106a65de8b8d167615147aa40c590422ef43458989169e2e3459d8b0d035a2e3c39486db1032271c48989590c324e72046c0c9177a0504332815b0bde032c046880d002e208c3c18b03167a211c59f83dd1865023604686650bde03245de8141018a27b44808cdd103206a45a881f58e522d4a0d4c0c9177a20640658141028e385c0d1cf351679051e8e58b0e818b1a1c724408d811a19942f584c90bde05040ad85990192006c5de862f026e4ce406287c5028e06a414a87b70bfe468426d91f907ba581c27287ad03ea08a41338823122e39a20a0c1a300362e5c414860902810e8642a842f077d068e21081a313da337430480c900362ef440c8725011a550c1d081b115b10e8620f80930ce9068e0d184210d1602342cc92411042006c0648c9d085e53b41d0841f030515164f68cdd103212563948b8e8843006c046859924822e4460b88690f06031c14b8c9300f21f02176c009094a19f20d1c08d0036032433282ed083e17ac0d185ee883f33842f7924101d21eda176c665182e21a43c1884703aa4902046c01b29a61754064801b011a107c5de842105da20848d084db1c9227b44f589f3120236bc66e8913110210b430488192866181ca65809f160e2d8c58f824b090a0f7c9ce8bbf06ae3f047688f7b062110865de88210d1628944c48b4f171a2cec58681ad0abe0f7c40c89c7138a27444898c7b11020f0c5df8469027a186431c85291c7d107e04686650bde17ac81f890e85db2d3c59d855f05d9023600d8829011a40740a0408d8842006c60b88690f06107c41080c9177a12542a295510119157e5c6873d16c1023660b88191c2227143d68c7b151a2154046842f10760e822a2c8210d1656fc3488693144a2e34586858d164a2e3c40c83330db615a44e389c5182623341b581fd0cf512e62c684b883432c345a7882126ce2c9407b833308760f3469c81a110891086064801b177a2e4421089ed19ba2064303849da9ce2d92210c41f10421084a7644958036355a210c01b2bea107e00d866509661a9449e83b30cca305c14e88690f921e0c29c92428767006ca5941ad835a2d3a175cb4f1a322c92166c5370ec1075629c802f021f16a40a987c081534d3458340458bd6134c0548f5103a9006e337810f008a006c42d85bf0db2073c677883e80370114087801b0cde17bc2f584c901be03a42cc807705d62fa414a87690ec6577c2a186990c5e424499c401b821e19bc2f780450bd6132406f80e9019616641d9815b00360b321d9c07724820a4c47b83d30d321f742a2862c85d7305c6708a9b24850116175810f008a2ebc06480450cde2c4c2f78045227e4da406491a110b6007406580e919de51741ee8e431ed60d5c39288fd0ffe31ec7f242eb821e19bc06485ef0bd603a41d98e0d17d20bac72c84230582104412b87692bbe150c2e186990da2443c3174411a07e1da21d9c66f0bde032c064801d076646842088b1916b62db45d98b470e82339a208c10f0cde0ecc26d80c90bde032c00e841112fa1c9471a93690fdd10468d0801d2ad22c4c2af8b40876719bc087810b019200744148155028255a440c89c518f60cc4410951086631a6425942eb8cde3834920808d053e0cc20aac5eb12fa136437f9242821f19bc0aa810f10b616fc6fc86d902fe3a7a087c155019200743378d2d0a16043c0658f51059a02a48d083b313da0bac58c8b5b17422d1c9e48ce685d7208417543b399ba2ee49aa42eba34200749fc8bb91f9a41bc9aa8f6b138a0f7c5f88b1b167e12ec5a142cd8192142c2cc801d175e2c4c41081d52342136c5a087ef13da240466e835707be37dc5e88b5083ab490438f90b7108d060e2f780a99ea207540c184111c5602a20eace0d235e01c405441a39ea2205a0aac77d0cde07540d18d2d0bd60554827878904ae13640c1807705821da40f5d5df0a850556065805301920ecc00e956926aa271c4e689c519e2336c7138cb718f605541ee81831c56485c3a882eb184e49ec1ae833323e651a20aad569019217ac25b8053076600744148e0d108e1db4889801f095e50b43a882eb184e07ac5ad8ba116da2ecc0aa8afe83d7208461581eb0d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3934463833b09b62e845be8a3d13a222044e68e27138e244c66d8cf102f213ec3548ce5175246ec36d82370f62019c412865f0d3218bc09b917b07c2489c62480c1241a28ac07d83e3035503061dd82d511a23e748e34067968e0cec51e89c517e2271c48989590b96172434281950cbe1a64064862f031603e458c853926722b8c033879900ed02ae018800d02f20efc5dc8819138a31ec26d93f9077e31fc5dc8819138a31ec5f889c7167e4064594833b0956024e30280068063024c5d08ba90db60fcc0a7800d16fa172451e80c7177220644e28bf1139a303471389c719b633c40bc84fb0d522cc4072803114d636fc75b805d15fe030440681091632227c0b1834f05aa0bfc0c5843906f2043407a80fb25661c9c05580150df21db414e81f705a2396c4234163903227346068cff1d6e389c4e38cdb12ba264c275876d0ee214041ba83570de60f7476085e6821300345be8cf1081e058a060caff138e33c436d85c912b20ccc3028b1915c6103c060956c8063024c5d080c707e62ee40068819139a30340bc8ba9166203945be8a3d029e274444089c517e2389c4e38cdb19e213ec35487b1021220340c782d508724834515803106f211ac159823701f61f3c3939226831f20340068b7d02be227c5f4839b1631042640c89cd181a039436d85c9147a274444089c70d5225640098333067a2c640848439034a2bfc18686b9031e11aa0d2c40f138e33c40b1c0c106a20d82084c7b10b92273471389c712ae257467887b302120b542638643097a18740b185e681270fcc0a780c7177205e427d86a9103227145f88c7b01262c9c25d8b988127003440c89c518f6208461589c719e23444a3893510e760da44a7836b11b627346068e27034a214c21d94f716421b6c67d85c905aa024c4ac41a59032271c6788d1126a2271463d882128e21cec1b58943077627444408bf119b61ebc80c884f09de2ca40d28b110666287c0f3889f1afa34e413c852901ee0e2a0d2c84f0f5e20644e38cf11a22271463d882128e24d4439d836913a222040d28af7061a442c4c3841a834b213c3d793511032271463d882128e21cec1b588db077623445f889c719e2337412586050a461f3c18586b3120e4f020bcc4f7173a2d5c5d98bb9103205e44e283bf034a31ec66583bf001a2de440c89c7138a31ec5f88ba50db6130e5a18a35165a51ec19d84ab098505e61f9814f10422ee440c8179138a1a4463d920f10a905e60bc83f3029e208440c89c518f6483c429417997722cb49078b9d001a2de41f986a9103227344e289d1181a31ec4408179174a1eec043836911f2230c2a386050abe070402f950c8abf11ac55a84688a8f1ae49f1823301ea203467e8ccf1855130e342895885ab0da40f9806305a912b610b8e5a883f496c5288bc4812702240308092869f207420f41f387760da414c8987098634d20f3c5c912ba33c44ac8395097a12b437c8613069d023629c85708113079c11d402d97a2271c66d8cf106d207cc5618089011a00b220dc7390b922f444e389cd19e2257471395bb05aa130c31f85472ad6179a1f9c41b07e62eba2a2cc7f17310fce5dc936928424a0c1f9441b975e106c5dc8b55177a20644e28c7b17e22eac5d1843389762caa210c3371585106e5d5841b0eda2d544da882116560e3421d8c7f1745106e06393b917722eac98084fb0d5200345bb8b9b17460fcc4e389cd19e2389c60686f50fa2275c4c984c318d90fce78d881885ab253c16a439b881e0dc43618e5a84f3208463d8bf1199651c439d88bf1a71031e00680c7146507d632f80c90a7227ea07fc38d1c99031e0069001001a031c21d958a818f07d4063800d01fe09e41f989ed19ba106c301954d0735106e5ae874108350fce70d88531042037c42543b3829618ba07fc0c707e603fc1d989c518f6386c42988571042212c343865f019218bc29c854100fa0534079924117d256ac546441f92aa1f5a07fd569001a03fc4f68cdd08374f5c59040ff801a3d7c429885710421a1c07f43f383ea003413cc2791d2d0efe411884a876755a4301839ba7ae2c7a16ac9870b5621e43ec42798f5e091e3018b6483eb00340d0cf3916d1037e3c4820b0cbe037c1238539248105e639d814f8d3203fe32f80c90c5e14e40a692411c19037e32f884681931a6432f862c818f003484e40938b5642aa00dc4d71b190036064801b001a024c5828b5b01be2ccc07f80c708822d2206fc01b0126003489e88690f26031c7108b48818f024c00d841a812700340fa87931c42024c13c81f50036031ca69800d0f26032400d8bbd01be23f44e2881928661c946b981f70e11037e064801b001a037c3458821210d037e5de89891676554c1ef80ff10321d2c4e389c519b631ec1aa839b03ee47aa063c09304f200340fa80c900362ef406f89c7018e336c5a3937b1ae61d2c0fb91eb175d037e33288191aae1c944be40c78192024c332800d03ea1e4c4238e59138a31ec06f86870d4a24f43ef87c10ec60a4406340df8c5e18b40bc8bd6812700340fa87931c4206846fa80c9003600345de81f505aa068404989c518f61e4c410868b10aa21441d9842f0f5a0e8498d94772482104c1df40938f2620646ab872502aa25ec04980df029d0efe77088ff0e9627f21cac3370729068616a827903ea) (ReplayFast.packedGroup 6 0x4c1c66487cd143a2dc45b98b2116ea559c58489c7138a0ccc6788cdb18f62fc421b8379183e48a408688570f5a167c546804703b504364e888810d0e1a34347810d0632152430488b9248203f41e591af0a8202ba0d1c78310a621543d686870b3e2a344ea866b03b50436346868f0219065663d8bf108e105e65b88b4b16422dd4ab3843b071a271c4e289d118f62fc44408b371ebe208c6f3863123e244342c2800706d205e20c7c783021e103c1b883d90cd619a49db418796e22d2c6988b2082f306f4479855e82c703741b2414f8d0a0dba086c087037223e42af40d58cd209b2053c137006221a45f1800d014e1e240078c5d1a5220fc5de81870e4a053c3d680d5169e2c14390810d1666108c94f82cb133903560188869026e029c0a787ad1a521c94006800f177a20644e28c7b17c603543908e1b021a4dfa0a7c789107e31740c387630ec20b04618807681ab34547cd8162814f00c40068e0f177204dc018886917c600340a78bbd01aa05e40c78601177a20644e28c7b16e6029c590418f9d2603520bcc00d00622f8c0a78bbd01aa180480c40d5977220644e38cf11a22271463d89cd181a2dc45c98d15171e3e6c5c68b0d28e2287c36d92cd18fe1b34428815d087e10ec43781f300ba03544b7414f977204dc018886917c600340a781790d16180480c8c7d164105e60188869026e14bc5f18f9b0276271463d816390a610ec592402b8056009c01491611411053e89c866b0cd242fc44740a7943a10ec1c68c7d27ae214c684868f139a27442978e2711022c247948a5f014e21e435a413b969e556c9eb8b24827320843574137801a00c4a03410da47a21043358caa81f750244a340c9866a0f7c5118d72812752dc59f8b11108a214c16d8bbe80d7336c9d8895880cf0e8c8384031806200340338d5b021a03240358b5b16fa2ea458c8ba10b9244fc5a3882507ce024c57f40c99ab61e0c42d913f18ba20fc07d8e590192396a035c031021a20840338d5b003a1e0c42d800d00d62d2c5a88b1d16a62c142e486db0666180c4ac8b49121216fc89f84db183e2bac3a795030556396cb0a913480d700c4086882100ce356c00e878310b61f34006913f09b6468409b8109164e2c8459486db00d504de00e8929138a559caa188190c06051c0d18bbf05fe470424e4109904231ec5f880c727f2332c39d93f3277a0ddc1b582370e361c5c38a8a2f06e503ee42d89e705863482063cc7b17e21cec06f406780ce2eba049c00d16fa00c442d860316da18142df874f15c6237c02784f3106a149c270899b01f5019e5958b55006204240638793021a019c9b484db10b6003404991a1026e20643928b770b92180c09c8dbb27f227b448088fb0e261c24ab08b3e82731eb42998b66826f271c79b8cdb0e961c245a08f41162504265958031021a019c006809316aa468400e930126d2136c0849567103218142e48147034625644668f1307be24244f588fd0d221a4c1ab93f9019e143a086c85b0cbe1a641674109a6d2271c5bb85c92ae6256207dce591565037e87e884481930b2caef87692b5e150a063cd5b003902ae0a9869d0c5d024e6ad803080cf44fc018c06709b6024c8d0803121da02ac5988ba927c62bfa055c01d077e11cc63f96048063024c00e8067018e00c40558789001a1d3472380c923d634a438383dd1cb220ecb0381f7099653940bf80c1269602b462a8e3917a61cb44e290f118f63c8c58c40c1809e2a1a049c0c70062019c055878909b600341c281f50e4a1d345e38819138e271463d8bf123763e2c1df93f91d0231fc80c86931652024c59f40ab80ce136c01886e70182092c0558baf003a46849b493b910a627b44f5890119ba244c40c8bc9175631fc5a98b29167e36ec6b983df03b9030626d8baf178e4da49dc885313da36bc66e8f8b239e03ea055c0c70062019c9b484db001a364492d8baf2772214c4f68cdd10322f0c30280ad18fe2b6a033c031018e03043c4839b00ce424469980ab01be0424827925d1cb50426920841309aa2a84319939681f72bdca7b908281cb483c5968afb062e2e92060c0c70062039400e80c1178d03965d78b5517562e8c5e989c518f62fc421940c9908e530438440c1881e00343a68d91043625fc0788cbf07b23eb43ee8ccd065e0bc400a827f035e17fc28892531dc61c3a055c7890e9a39f46c2408d8b72135404640678f12324c3b18e5b119e5194827405d90421cec7b69471158500c606383f3006201745ad8b51177a00345a58381163a496c5e38a5117d22d4c83781f500ce1b6c41085c916663cbc9fc405d80620e341d183f324da0e040bc80c7177213ec354800d166200745e28b21141a107c5f48b2903ea1ebc36d88210b92019c9fc8b1b13da27ac4f789f31a1a369447d89571c4e22044eb8cfb06860d2402e80c101561a4c09d8fe881832084348857b0c3502ae1a183411586238c18284a5069e04e43c84067881e0dc42568360806300c45a88b5b001a2d2c1f98bb91032271463d89cd181a271c0bc8b1d00ce276c599814f104217244298b530db60dbc67d4067806241bc5ad4031806202ac5a38ba1001a2df45dc8819138a2fc44e68c0d138e2cc419d88c701ea019c5d486db19fe13942ff8e4b0d31019e06383f31772003440c89c517e200c40558b471662)) (q (ReplayFast.packedGroup 6 0x5c04c803900d6310c052c00d08324c3204cc025002e042c035801d23422f444e389c518f62fc4052809926d2395c345810d2736092c0c78b2a821b19940ad409980d6005c0858025003a46845e889c7138a31ec5f880a50132411c04c806b004a04340cac30126fd04360358025003a2f4400b810b2342271c4e28c7b17e2029404c810d0496063c411937e831f2f444e389c517e231ec489910917b612ac1dd836b117a236c0c7937e821b271463d8c9d0c023582052cb251a2a2cec2558445000e276a04cc183002d00960128bab002e01ac006810d004a005c0358b93005700340e38e92804b02645cd8099002e042c035800d014a04dc5c894050e7200747bf89c719e2336c01589c518f6003420483b915f2065433288470eda2cac589902f101244240124195803a1ce44108b1326a2009459540a5802e01ac00680a5026f00e4a7a8c42814b026400e806b17a2271463d8b91001a065409b800d081201ac33280a5108e10bc7328591260a02420cacbd1138a31ec06d4099802e01ac006810d0132005c0358b8d03061fda09bc60104d1026600b806b001a06ac04c8017032a04dc035800d038e51b20cac00d2402422c5f48cf72222577c2d8413780d6005c04c81b917a2271c1dc810b001a07740ca81bd1016180409b8b08837b2f444e28c7b221218045e889c719b61ce4678802b037907765e889c719b61ce4678802b0772042c41093510c02060c0decaef004a2c220dccbd1138a31ec4e38cdb0e720ee4085800d08c220a45928a251a2a2bcc0dc8b0d0666080c01287b519d242c43b8845883730434006402597a2271463d8bdb17e2273465b8e27138e33c439c800d08c220a419994dd040630541b490f102de246420082b3130e018c12f87d91f6a14240124099801a005c035809903570074086c03908f2310a04cc06b021a2f444e28c7b013256b45924099802e003404c860104d211e40c141a5927a06020c1c1c700190266006801700d6026401c847916c2180c1344099802e01ac5e889c517e2345463d8b0d29ba0ccc51289cd181a271c39c800d038e09a43018b8f0db6275c4ac80130d9a129c471401780d637ec0358a8500d648740358cc9002e3bd40358bd1138a31ec04c8183014a11149fd418398f6060a04cc06b013223920d1c6370c5d02660358cc90132065633280448133003423c801718d63dfc4e28c7b1dea026423f401780d6005c664418f90463c8c7378f47067611140f84183964a2cec7918b8e83031a7c3178153002905fe316862f1b6e503a086c045001a19ac3348be900ee0a5c2154045801a10244238e0d146e14fc3ae85b12231005e0358a851aae043400e80171bf62f444e28c7b02fe1994022815a82ff01ac06d401780d6355c086801d150a06c44e28c7b02fe1994022801682ff0074035882101324e7c0bcc68b164a2cec7cd89da802f005c2f7939f1ea22662086c00d0b324bb206dc1391721011602285ee813320840068f21081201ac0c18e5d106e0e84345925d171e2e4c2178c7e80d700342608baf01b600342608bb926024ee40358099003a20644e68c0d18ad02660358179001a217c0bf901a80d705e49808bb9001a043400e8819138e060404c83dd08122c4c1df91a100d62dda0c0c17920350436006885f0752043472d843118a505fe1d581d3271102660068513013105e6337800d10be424c2d9883e826f296c5908b75203238fc65e8b3704d22bba086ca930019036e4ee800c814f22d41dd80fd1b5500de7b2892712b100c65f685ac801f22e407e400d806200349838031001a383c086801d026e00dc00780a70f0600c40068cc91886138ca3682dd0e924d8421d833323d61c1c0fb84cb02f218045c793e315e6391c29e80db018205fc0c0904e82f30ccc21d8821143a2dc40c38b75151627b44f589f31eca311c11b89011102391c1ba8a5f015e346c06c410d821a029c09b8037006200341dc890b0709043609b8037014e1e0c018800d1992310c9bf874919e60dc436085970e0e16bc14f84cb02f6011a01bc00f014e00c400680370219052ea36838d1c1d04369838821029651b47078d1913da33740869566829700743e6868b169e2dc45c68b25161a1724199810d087620844e389c512b21b6c0634037806200349838037001e00c400680d513da3374ab2410da7ae180424a8b8c81ab20840c3860105d500de018800d260e0d1c0078031001a208434586910d2628945a78b71171a2c942e4838d08762e3c39486db103215a44e389c513a20eec1b58cf1002625645f8888111a222dc01b84bd09c6489c37c80fd22fa471c8ce400f801a00c4707800d014e04dc3c1810d031e003c018817906021d2c8f58e470432466438384cb26c214f40a580d50d0e136c98387cd10463c0c11382dc82f300c4006937e801f1e0c00783850e9235bc29c93ad13f6543c0bc418f814e04dc3c1818f026e029c3c1810f032a068c9a48ccc834749041eb829702f2211a0cac783021e490485d80d4831f19a40ea40d581aa18bc0bcc66b00ed043605387cd00620034983946d1c1e0e3421d810d26fe05e4411833b0c022e345c7872927ae15a40ca89c4821b0034018946d260e10ec09b8031001a029c983810d0c0234545c68b25171e068c394930a821b00c40538137031e2ef43c1810f001a) (q (ReplayFast.packedGroup 6 0x641238b0916e62df4006801716f62dc450e8b750e5220644e389cd138a32846068c7b17e223bc4428df303e9091e00c934100323d6c3008b8f001a005c36d87290c0228945ca93071032271c4e689c51942303463d8bf111de3874366946d271e27d20fdc0170f761ea200cc01916e6296c5be8b7516120074006801716f61ca450e8819138e27344e28ca10006303463d8bf111de2cdc5bb86cd03ea068e00b815f1a460ff413b8699194a043c0d141f593ea537459040a7802e0ff465281711ed5006605380191fa106f63178147829a09dc0874019801a029c5cf8ba1173228a40a385bf037a1c94840860515b2013c46f852709e6266c270915b0ada2d4400c8909164e22440eec5d9007d00660068b51173e3284001801921d62cf415581a4837b00345cf8a290c0a2b640de8819138e33746508003167a2c9c5208b5110c2326c0e986992c2a3eac1ee8e7e838f1a642df91350da218bc4309446814f051c0539551032a091c0e3801d1031071e4e389cd138a303463d8bf10c062db400b8ca11c3a23bcaa88cf11a221b6c36689f529ba2c7a0cac00d0a35029e00b81470b7e065405381dd0e4a4204394873f009e237c5d48a2d038e149c2798b29120212dc4cd915b16a639b41c186f10dd6176437d41dd828e065405381bd03ba07c65d486db002e28f440c89c719e2328450f91d911de38740d3853b03d725640f3c3331661077600b81bd1032271c4e689c519ba33c46508a1f181a31ec5f88d1111de387408681c70db6319c03486cd058a27d446e94dd0476316427288df15cd071e2df8af70e9e013c46f852709e62ca44cd8a4122b62d4a053c00d176a2e9c00680170db61ca451c81bd021620644e389cd138a287c6068c7b17e21b340e389590b9a152c59794dd014d071e00681c386662cba0decbbd140606ae64d88df04c22a9c87940fb801a1b6c51c8afd283e03ea0cac147003a06ac0c78915002e065440c89c7139a27146788ca1181a31ec5f88d1111de3874a6e86051a162b6a0d5c7290a31065600b8819138e27344e28cdd19e2328450f8c0d18f634444778e1d021a181456d8ac70db61b346338069224e0d1446e8acf0476363c2a8418f801a4c820c1c5bf226a1b643639614828f337c0068017161e2c640a38b11162e282400e8b01103215a44e389c519ba32846338c7b17e25464589815b0c8217247d591d10576060c8d187d5034d060e006801714122c5c582883311cd056e00b8b01003a16fc58c86a90d32326c3958e3104ee214c03787ad0956076c8d041558bc21bd2097c8611eae0ca42a8876d04ee1eb43e081c317d504ae0018b40821b005c39f8203077a271c6788ca119b6287c4778e1d01364eac0d38727193d0316316854113a90266203809880b700345d64019801a005c5a88b9f00422f8200bc019001b005c00689dd00b5005e02d80c51ab6005a062c10d002e003402d84c1018a2ebc02d913f00b60034595901b03a620848d08b7716821724222909d193635dc34387ad2602216202dc05b021b00346538016814b07ec12c405b801a016c022c0451991016e02d8017014a04bc006885d0f2604ac0aa8b9108c204348d84155802e02940979406814b005c0068ca7014904360868f24814b029400b87cd003a016c41490810c0251b450e8b0916e62bbc52d8b7506660c04aa1902f27ea08cc3a98c15139a43c42ac8cb7158a05bc44c40a5802e003442e805b161a2e443c18ec7014904be006885d00b631744f3921f191504ae763800c821b4a7c5a040a5a60e531c94f937e80b7003400b8ca7014a003400b885d021a04bc02d8c42821b3324052c00d002e043465380a4821b00340e9812f075e1cdc7c38aba814b029400b40c5801a2174491879b19de25cc6a440a5801a11dc61640998b62125a03fd30100d740bc57c401b8756373a00bc01700d64c1c00b806b172e4d6c0528017175e005c035801b03064c1a00dc01715c6005c035901c802f005c04c801b018a01ac00680458072310a00dc07f00d6501c00b801b008a01fc04c806b021a0652022c789001a01144b9866901b504360068c430c6a1d340d5407f8036199400b807f0132056c332815480ff1994006818f209e322c26c85391305006e035807f1726006c749407f8036007403f860117864064390407f803a006c035807f10422c945868af325460ccc1178a5d26a227344e28c0d18f62fc4255836b1286043427d8b8f26463e6c158407f803601aca0380170f12003404c807f0c6a1d340278e470e0e04ac2658032821b01ac621407f80d6310c00dc06b021a06f45c892bd0132005c03594b30036135c9dc807f0e4106f60c18098821b005c0c78a27021906e64508ac2835725cc0d5409980d6026466440db882e14fc3404099802e01ac04c91371115031689b800d08320b244234099802e01ac04c8665111502660dc809900a2005c03580db13da33746ab84d71f0203120dcc0170f12003423f850b09ae408c2cc8a770cca19e44678d0103d506ae140904e831f1e240068d7508fd02660358cc9002e01ac2208d5680570dac33d886e804b07dc1ba401780d6003400b802517263d0c0128bab00d600945c9802b002d009604c806b171a005c00680250072181c5b1402581322c9c0128b3d088a208c00e8544821b01aca594099801a) (ReplayFast.packedGroup 6 0xcac16342a9801a00642ea86a92102043c03f83092a86271c6788ca119b6344400580230006509c4e28bf118f6273460682a90627196c34c81a50c5a0a74229853929310aa600b800d19e232844779081049f344469181a382ba0206a6e93ee8047005c4778ba515ee1dbc4388203013609e428e81a726a20204154400b802e550c4e38ca111de42046788d1113a222044e28bf118f6273460680030032002c011824f15d22bac0d183f5029e0572127c017194223bc0018cdb19e2080c3f38b3303460574115d4dd1639008e5a98af70046439a005c0172a86271c65088ef210233c468889c518f6273460686a90baa218400586db0d9a319c11587c1049e1d540f9876d04ee37a46248eaf02be14740fe834b05860ab2115c017194223bc0c581cb0d4227d43698d230cb507ce43087c10ffa1ffc2db81f28017218423087cd2102550c4e38cf11a22271463d89cd196e000c2ea8af7167e080c12f9533059608ac0054309801a01fc0879081003246b45048b191ca62c445728819138e27344e28cf118ce303463d8fbd00d20c245818313160a0c5c165832b802e20644e28c7b0faa069c1fc8ec4862f005c5828b191032273460689c518f61b340348ae5138e33c47de8bf11c4e28245808e31184e523468c8df102b61a4c4ad4313803227346068b111ca64204430825f0eaa52343d69247248a08fca3b91f5131a4192188c8610cb602ac89a912b0d361b1c00a4309963242045888819138a2b945f8830793562c02127c861049d01fe0878b13004201fa12fc18323ea19b43c38327022e175c8e687c0849f060c92881178b7e588c0c1410f801a005c5d386db176a507c57e8b171472420400c9543299e271c4e689c513a233c466d8cb7181a31ec440900d03f61b3402d810f1762093ca14915f18fe33ec65e8e11093e067c4a3802d140d043e00b800d174e2bf4a0f900d0ab21b6c36681fb0eda2c5c35485d50f9a0c245a2831116b2045c39d865b0d32043c3174117865a269c3bf83f1060e2ae47ec80d9022e097a188c00d162e2bf45d3941f201a15643e68309147211840e184588613003451c83091f222262185c017066a325a184c3e9191d0c1600b887a85d700347f040c9801a005c5ac8b4528460322174c0170eea19146f44081802e358c40c89c719e244a44e28c7b139a32dc4ab8203205e54cc507880f10221fa4040836885531ce415442c38cf62562154c0171032271c65090331a4627347138cf126a24f7c3b78871225219141628299055a23e44a88ed50b5639cc55487d9040617e212ac2c30ff9089e5a78b2508761faa031cc7b002e10ec68c885319960674287405f801a005c5ac8a39168a508c19a83df044e386c7aa8ccb04aa2efc0a7846905b6286c479831100be018c7558fff05510b7e21d82de85ab1d8c53887ff05d20caa167c66703490b2e34c865b0965047608e92488593485c7d642c784f21472161d02d0ec10b065a48a41163d0a26660801481b3017c0ff83071e960d742368339038247f406c42818fce2d6a11fc86129c25852005c0171bd2191c40c89c719e244a43228ca111de0ab476a82c511f223740d3829917c227145f88c7b139a32dc4ab8cdb040640bc0059533101e1fa4a6e8375077602cc348891f1c2108ae00b877b1032271c6508d230ef20b1447c8313055a3b5446e8299138a2fc463d89cd196e336c67882030016096487894dd045620ac1dd867b0d2219fa005c2032a660c4c12c823f0016000436f8eef188909e60b8817306b902660e88098848f005c0b9876f03ea204436f84ab00ba22f4475891b12ce1954031828907fe11141e48f468447005c438876f17a2271c650882f02e6271463d873926a21e7c4e58645044621d40d394710e760da2111cbd1139a32dc71389c719e21ce415b83090dfa1f642d38509202d07d60b986f71cc60adc28e41f3864200520a7c0171931017600b83bb026a33a45544019801a006402e8cc4821b005c2e4803681f71cbc158405d80320174006959c80bb003400c805d1989020660a852d01661a4c311405d801a005c00c808100ba28a45cf8b0f173a2d448ea8bbd17722e6465288190ca2194c4e389cd138a33745d08ca11c4e303463d87eb148242bc9f98d2504460a643668ce91316236437190ab0475017600c80810d52005c0068bb9235a2ef440c89c7139a271466e8cf1181a31ec688805d01f64f7cb018b5a81f7005c65088ef16ae2ecc5d28c670db61b341a2405d801a005c5dc91ad177a20644e38cf11a22271463d89cd181a287ca148bb1176a2e9c0a782c7259a214c36d93f30d9a10ec21f886f005a017412580fa810302047e881f5003200740864081801a005c00c8bb903ea118435484fb003a206408689c7139a27145148b9f173a2e845cc8ca11c4e303463d80031c3a40cc88090af18fe0a64428819f124207c422785f70c4a370439187d71eda08cc04041f1802e02148a3834e821b00345dc84611032271c6788d11029e4fbc0f88017066620644e38ca11c3a23bc4e28bf118f627346068e27021a537487e815d174a1dbc8808299113a04d43e9415d802e342a0a7c00d002e2ee440c89c719e234444e28c7b139a303466d942917622ed45d392cd10a654a442886db02ba07ec0cf858103e6053c7ce8a0683eb00348d68019803a)))) (q (q (ReplayFast.packedGroup 6 0x1ca436d8819138e27344e28cf1181a31ec5f886cd03f600b440980810772015c59784ab0632016c0a380a9244e128c2e980b701763dac84483dd085e46bc1eb80af053a150449e83ca8153005c3948819138a31ec36d89cd181a1b340fd8bf1102612ac19689a70632247445889c719e2336c914877f00c210041ab80878c12010a02bc017001a1ca440c89c7139a30344e28c7b03f61b6c3668b9500ae30dc5974081801a005c5d387291032271c6788cdb005a204c91489cd181a271463d81fb0db61b345f88913172a2d148868319010e23044788b2f20ee39bc7a38c9d046e209a02bc5cf021d00b600b800d174e1ca440c89c70db6070a005c00d0d5200642ea800b049600b402b8bb9235a20644e38cf11a2202040688bb301be02a497740d1802e1b6c40c89c7194223bc678876f10e2441c663882f1cc607f40b981bb03ad02a60068081177220644e38003284e27145f88c7b139a303427e8bab0626005c0068bb9194223bc678824e8103005c00685d50d522ee440c89c719e234440019427194223bc4e28c7b139a389c1258ba517522e8c9ef876f10e24bbc4178173010214740fa8a3f0a922aa43ec87ad01c229a447985410a7e1fa42d88efb015d020600b800d174a21c45dc8819138e32843b7882f02e62ea49ef88ef19e234444e28bf118f62734713824b05d20b1414c88f901c21f4c040813480af005c016800b0d5200642ea80a900ae1ca436d8819138e33c46508cdb1a220adc0688b1916b62f844358779025e14742d28b30825f005c3948819138e32845f087790db633c415b8cdb1a460ab43f381fd0cf607aa068c0170e5220644e28c7b138e1f3412580d10cb6037c582800316662d5405581470c5e1a1c34d885505f2005206fc0170e5220644e28c7b139a30340fd89c718ce1b6c6788ca1056e274444080df13ee10fc6f88c190abd037e00b87290db61b340fd815d010e0fe447c837f1949034600b87291032271463d89cd181a1b6c36681fb138e319c6788ca1056e2fc41958b051a4608ac4fa4057802e02a40168ba900ae2d4c4958b1107ea27ac0a789090f9a2ca4a7b833301bd015e00b8b1116a628b435480190baa328400188ef1392439c59f8ba30eda1de431b80570a3a02ac0af87c103b5015e5888b531942272466d87cd0032015c3788e6d1651015e00b8ca111de28b44e487791a460bf44608057135a0ab414c8cdb07ea4494001895719e220643f389c513a233740fe8c7b110224cc33d814f087a25647b08339072a1a4400b88191c222714b078c7b027e2014295862281530064430807f002e02a458c8a3d05521b6c39481bd00160ca4430802d00320344484828116da182c5718d6b03a61cc48798205166246841ee842f168e42241bb80f5046e49d444980cb00ee0d5c153890311fa308448888cd1b12173c0d440d180062d1c1028ae305020342054c2a90e5206f40058861005a006440c89c719e2344403f80170e521b6c40c89c719e2328415b89c518f6273460686cd025e0ca443082c70152348c4fa818b0d261f0442a842f0596094c184d34317fa16f4a9542cba1e64a9c59a40a9858e1ca440c812f1606081405442b7802e1dec41782b70ded0b1e00b87291032271463d89cd181a271c16183ef1d890b0e00b8ca11e661ca436d86cd18ce27d42908dd2855306f400582c30552271a161c01910320a04aa842a9805a2ea458881bd10c2002c00c8003167e0aa412f95508553000c59f820515b62064097860b16c9094e13b867103a2101c11f91d6840b2184102403b8b7e15446ce803a840b35ac3989244837b005c016802100322e8c3948de9103218dc12989c6821f003400b8cdb19e21b6c3948a39065a0dac4d3839512b248a433d81fd0af2312203fc65b0d323cfc89a817e805b003400b8ba70db61ca45da8b171472002c1258019103227344e28c0d18f607ec366805b00fe2d640878bb1285231fc67d8e11033e10ec210802c821f00345ac87291032271463d89cd181a271c66d8cf1162e1f3408782050cb61a640de805e840b005c0068b590db61ca436681fb162e28e439d836b0cf6070e0e18958821f003436d872914720cdc0fe90d9090a0d5462486f902de177203fc00d002e1aa45d387290db620644e28c7b176a273460681fb00b61b344e38a39021e2ec4a148c7f1c22067c1b5807f10dd043e006828116d60b2c00b800d0f9a2e9c36d87291032271463d89cd181a1b340fd8bf1138e336c678820518921be450785590552003451c832d06d6269c1ca810e840b003400b87cd12ae33c45d386db0e5228e40fe82a906320dac10288c10cf6018425f8e6312b238fc05e854f0de90aa600b800d29ba2cba102c00d002e08140fe8cf1174e1b6c51c832d06d6269c33d877f12b212e41ca428190c2060c9288f56821f48a43bf409b8aa251ac3e0407f965e0ccc75b82c280170c2403f810f21020064aa189c719e2328466d800b15fe080c14080172a86271c6788ba915fe080c6638bb318761db480690811942026c0018b4711de34444e68c0d196e118443082a91a460a6447a825f210a2db427f87448553196c18880ab00471d540f9400b802e043c1849543138e3284477908119e234444e28c7b139a303466d807f0d5200642ea800b004613f40fd8c6715f6080c15492ef21ce) (ReplayFast.packedGroup 6 0x303465b8cdb1b8221cc3268da90aaa002c104808706e9002e4c2823304ba1aec1bd8113037d00060068017001600040e28bb9141646b440c89c7138a328463d8bf1004a2e9c5d28065000623bc442887113964424a1386371746069400b82d31ec253745944025802e00340008bb9001620644e38cf11a22271463d89cd181a46b450581c50db61b3401296031802425c00b8ca111de22144fa4025801a005c0058001038a2ee440c89c518f6273460681fb0db61b3471389c7235a282c230802521ba2ec470888532a521a3c1b4832d11e6251401683b9140e0ccc65e8959016235b2016c017001a002c0008bb91032273460689c518f6071436d86cd03f6282c00c85d5235a009486e8e110d1e0c643908bb104e6214c9949427049600b422281b8804b005c00681c5177220644e28c7b139a30344e38cf11a222fc46508a0b11de22140d14001801a005c0058001004a2e9c5c78b1117522d4c1fa804313d62ca4a7b8fd71a31010e0068017174e0fd4650886b04022ca2012c00d0002002c00c85d50e5220644e38cf1194234440128bb516322e5c5ad8003110a01944358baf168e18dc31e81470c5e24f400689c7176a000c5a383f5053a2cc41ed842f03d1009600680170e5220644e28c7b139a30344e38ca119e21b6c0128b17161a2c1415b8c0111060572012c00d004a2e545ac80170e5220644e28c7b1802182400b87291032271463d89cd181a1b6c3668bf1138e010c40980570876214c2e2908880af00345974043802e00340e140258f9a009400b87291032271c66d8ca1110a0ff45a78ca501be080c13c40258e5220644e38ca10db633c415b89c518f627346068cdd02ba00945a7843f1265009600b87291032271c65086db19e20adc4e28bf118f62734606815d29ba300458e40018016006402b8001004a010c5cb87291032271c6788d11138a2fc40f3806b1662020e672823914d501ae36d87291032271c6788ca1056e221403282c5135a249415681a700062ebc00b86db0e5220644e38959168e27145f889cd181a1f34598806b085e16c41bb90890ae608dc05d87bf1db61282035c72908c201ac2288377046e19ec0dd406b92861b6c3e6818b01061f043df8efb0e3a3adc25384ed0cf6123c2c480af04ee15043338a3680cb005c3bc864d1bd1010e00b87291032271c00186db19e2328415b8d11138a31ec4e68c0d12ae336c00580190baa319c3668069016e22140ae82ad058a019417e81a70d1e30dc45788db128623c44a688550516065c03580430112228411d8c59094e0502044c0170b9e18f4296861e8087204c60a810f008501ae00b801900161ca440c89c719e2344436d8ca1056e000c63389c518f6273460686cd00d202dc442815d0d1e30dc42a842f055a250c46d846112b20e540d4806b0496022462c84e71362489c01081bb234101ae00b801910aa10bc8d0806b0377051ca7881b18cc61e140ea406b804201aa0d4c0170c7a24c205bc0170e5220644e68c0d138a31ec4e386db19e2328415b8bf1016e029c0ae94dd1649043e10181ed201a0334251848e816f0ccc5924025802e015c00087290db6002c40c89c719e2328415b8d11139e26044e28bf118f6273460689570f9a00642ea8b19161a319c3668069016e204c012864f106205940b58031160212ac1dd8319021e234449b88a10496081c37c84a30989055e2a086870795043e580881315ca41fc119837b094e02ec2e94031802e193c34585cf0c3e1aec2968607006102de00b800b161a2c6400087291032271c6788d11138a328402b8025202a193c581826510620f7450980a9828e0f547d685b1127a025629f83ca804b2c6439486db1032271c6788ca1056e271463d89cd181a005c586872902ba30dc580400180ae002c00c8ba90002271c0d888192a860ebc39295510652025481d4001802e02a400c85d500162c445168b8f1942336c72f888511de0ab445780b70e4a4204aa88329000227b466e81b10c12414402180251651000600b80190baa002c5888b8f015202dcaa8908106521c94409800105a62ca402090fd17e606c2000c0170032175400587cd162232844778a2d171e397c44282fd0152336c15680b70e4a420419480011142000c59f95510e7e0a644d488d908c208f45d182bf028e2114087842f03624e5c82882c90081043e00b89c517e228b414c8921116a204c3e681a8800319ec3048000816f005c23087cd1032271463d8bf1021e005c65088ef145a397c4428299135220644e28c7b057e005c65088ef145a397c44282fd12ae000c14c89a9034e22ec0ab88a111b20ab445780b7047a20644e28bf118f6248445a881303532114227837b0176182407e4157802e20644e28c7b0d161c842e8863d05ce1ef42bf960f02ad02de4098087182902a600c800b16222e3c05487252102554419480b7138e06c4097c3af04c212a402780410482334a05bc0170152328466d80b712b21ba4375882d1f4a0d62054c017145a1f3440c89c7138a32840018c7b17e2397c44288ef167e0a640d389a9015202dc4ac93010fd2051c15f80d10d1a3d84087c3cd1651034600b8e1126361eb405785410ed60f2c14e893c816f0ccc59440a9802e31ec345863d057e19fa040c6070099015e006801708c21f3400580190baa2c5c5d38b95176a)) (q (ReplayFast.packedGroup 6 0x40748157039a046c0a4c3cf01f5046e00080e902ae0734a69800101d2055c0e68425286610cc08d8a25044e554c752411b839a1364268825502921db43d1811b0d1649f44f583128293073426c84d10e96391c812832500ee05240238d5684ab1d2c3c082550a7a391c3e0814901c651620e6c74b09ae142c52187a30aae229403b8c5104d644ea074c0e9161a401c12d800081d303a4000874b01f6073426b83cf8c0e02da0e6c6e500b503a62148001084210e426c924501d2355a08dc14d0cce205a074c3af0a7a03a40e683cf0bde046c5d48b6d0c6e1db439983e6879f0ebc07481cd0bde046c3f986370cce1db4217809507ce27641e7955288730004219c74b085729f49e3442980021d2c8f0442184b610942108b40884b000c4e388192aa6181c5b68b65084700dc58f442184b61d2c3c086e50e12391c4bd84d903ee14f40719433201e340a095c12b138d09be349826e806f000c48485670e2a39ba00bc017006d024e00b8092818f005c063441f802e130a179c01705e5106e00b85688833005c5ed42ed802e0bb220bc01708490c7600b831c801b00344e94215801a0852209c0171a45103e00b8894881300343074401801a1a0a1fec00d284d0fee006931883b300340ec4303801a0c0a003c017000d080600b8200845f005c11743f3802e29ba1f8c00d08510fa600b88e68547005c1514265802e09921f3c0171bd1071600681c487c7005cb0d40e1802e03821f0c01718fd048e00b812287af005c87e43cd802e53721e4c0170b2901be00b806e8787005c36643c1802e37ca1dfc01717810ef600b93f287430034a14439b802e16921cbc01728e10e56006944e8717003470f4385801a580a1c1c0171ec90dfe00695d686f3005c4c54373802e32921b8c00d2b490dbe006888c86b3005c1b94355802e4fe21a9c01722010d4600b8fea869f005c9cf434d801a1dca1a5c00d0eb10d2600b87ee868b00349f74343801a33121a0c00d14150ce600b931a865f005c6f8432d801a365218bc0171c390c4e00b94ec862300348644309801a4ca217cc00d26e10b9e006933e85b3003423a42d3802e3842165c00d20ed0b2600b9002857f005c9b942b9801a508a154c01710890a8600b92e08517005c3f14281802e0d4a13cc0172211098600b91a2849f005c7eb423d802e18e2009c017002508ee00b84aa8473005c819422b802e446a103c0170a99080e00b8fe883fb005c5f041fb801a42d20fac017199507b600b88fa83d7005c40a41e9802e25620f3c0171c91075600b8c368387005c68c41bf801a28e20dec01710a106ee00b88528373003443241a9802e18720d1c0170c41065e00b83c28323005c42a4171801a218a0abc00d10cd05060068b58825f003458b4127801a2b8208cc00d16f5044e0068bb0821f00345d340fb801a2e52068c00d176902de0068b6a8163005c1e0409b801a2e7a04ac0171059022600b882e810f003457e4059801a2d12021c1bb028e16c4351809480331dec6ed400b83221792000c00d002e00045cf8b0f1732002c5ce8bd3138e000c59e8ca12066274444089c518f6336c5dc8a29003217545d090af10a22e6c3438043171a021c5a8805928e2272431b877506560c5428e81810c5e150432c827901e60d340fb86c8810f005c0068b99173a2ee45d090af00862e3463f8b9f17a6271463d8851033e1a1c5cd842f138e000c59e8ca1206601fc1748d2326a237048cb93ee80ff196c18a81810a7254aa021c00d002e31fc5cf8bd3138a31ec428819f138e328481989cd181a389c5148df3110a0b646e082ad228e0b8c4a180fa8017003400b8001173e002c5a88ba117322c3c5148043138e27ac40c8b27087634fc38a885280d7243408c929480870034000800b16a22e843e68b0f173e28a46508cdb10d627242ad8b27290a39b40b8895e801700045cd800b00022e6400c804321020a04a734043801a005c021800b10c200045cf8ba117322c3c51480191032271c4e689c519ba328466d8003181a31ec5f88d23167a3db412f8b6300d61a4c5939469054a3d941dd836b11a201fc2e889590fc23704322896b1b5202cc05c83590e3234ec0f1407f824e0c7c427837680d7005c430825f16c6094c40c89c518f6273465b8b991c2221543d6842f164e01ac17f832106520c9cb0a8af523ea3cfc119839715b101ae43083088087002c0008b99161e006432d80432102539c04d8b9a8087003432d8b9f1032271c0018b3d1736051c0dd8389005d00b6430807e801700340008b9f001647545878b51171a2e84016800d002e2d445c68b9f13d62c9c15093ea805b003400b8b9f194221ac1008b26801700045c68b990032002c392908129ce2a14012c329025d002e006801708c200045cf8ba10f9a2e645878a291032271c4e289cf194231ec4c088851be6002c390868b0c7a3aec3dc87bb148e155435d86090a2d002e006801700022e845cf8b991032271463d8df3161e271c0018b3d17e2006423087cd14522e6c0d88147248a46bc593946900160a9425586e10dc60eec26380af02ae0342005c00d00022e7c40c89c719422e6458780190baa2c9ca34800b07f63abc15c90f08017005c0068b9f1032271c4ac89c518f637cc1528bf109560c64450836911860eec46888ad194222144e78981139a) (q (ReplayFast.packedGroup 6 0x4020815300be076c0fd83350f2e1d242df810f02820ae408c83df0b92082c5df846905fe06dc368805b0f021f0426f420b925a24a466e81ed18f620643888e1a83f7010402f800102a6076c19a87970906000c4e389eb103207ec3438f55037a2d4c5a58711081d07ee0a985bf0da206dc001892b09b611a45a980371639076e000879700b22cfc5088b371666172441e8b1a82a716fc430912b0d9e0744b0a87a3064226ca08dc68721a5017e02f811b008200040ed8ba916fa082c5ad8b190082000434c82551212271c30188190c0a019c5b6872515c62bfc2df872b11be013c59887a309ea3d8c03b8325043220043ed82290f8e447c0a9842f03f5095634c80d116322d6c650886b0c6e18bc0a38bae8417036c5d741db8416017c020800104aa076c58942558082000406d8b128417082c5d1820b00b6082c08d8b770fda0004020811b00be0cb41058b7704aa2064302873506120ce651881dd16550c263a485bf0d322b3c575872b11be013c28f84f509e63d8c49c8077079608640a980f30d92005212ac32d0416271c66d8cdd16aa0fd40a1830884170cb402f80410002076e3c081470d3218bc31b865d0cc226fc0ed82970f5a1b041ed83dd085e2b0429e828881b71e0410585b104aa1f04055865d01b626fa196c05f023601040008201185a1a6443081d323861b4c2de85b7137e49142d8905a80bf046c020800100be2ea45be80d116322d1c0018909138e180c5b685bf0e920cb46308b5b00ce2bfc34c804f0e562cc47b180771c9a086419282292a750cb65be82dd8c062db40ad8bae8543000c4f58909066a11142b3823b19ca01ba0adc8610e9216fc3c080431366072c34e8327137e1b5202fc11b0f9a0b7402f815b12da1f3402082dd00be120c35482a11682000c4e389eb06722062150c7cd02360b7402f815b00020a849188003138e206421c93ce80bf04bc02f824b0511056e16e811b065a2c245888b0502b62c4a210c63721a5056e581804108422b9439a80671b7a271431b8c7b17e2071c8f8815a884300042df86990c0a2b2428f872b09aa14f219cc7df000627ac484833509b6108459481f507ae0f34437432d85ba120c3e6832d10320ce42148003125627ac21c8b53029e024a21cc03708671cd4573442996662cfc0338ae886730b7408d832d1032000424180410d321aa43e683390006242449589eb09b610845948b53079a024a210c00313d624ac01b91f1163a053c03743398b7e2cdc3029361159a1cac29e432d938e337466d800318ca2ccc5208b1a85bb0004020820105ba046c84e420190c21a6489a82010cc21e8a16ec041023600043c0820105ba2c445818b070e6620644e28bf105420c1e1838ae485431d2c15042dd800201043c0820102360b74189c19502310b7600080410f02080415087251032271c001923085431e046ef86e48403218434c913513660c9c4df411b8082046c000411d8e6a1ccc576411b8cb61e5c2f7869902fe03a4316811b10fe36dca74811d0bfd05fe32d869902fd05f600292ff0e96391a08dc7a302fa475a074c65b0d324bfc0bf40438f0207ca020c043260e046c0208201171e2c3407d8a25169e2bcc0748b2484031f3400086e70086010408d860104010a261c5832c84032c2408c8a1d16e22dd45a58aef07ea019c39a89c713a20dcc65088810c9e193435b82a11572291a08dc043260e010402187cd04020a245c78b0d15e61cd440c89cd138a32dc6068c7b17e22e3c579873501f611843028603164a4c8c15283cd114e0de408d42898086010430082018f9a2c245ba8aef0e6a20644e689c5196e31ec5f88b7107822bbc39a811908c218243038b21188e0a941e688a702370da44398a9c8083010c98380430082046c5c78b0d169e289407d8b71164a07760ee883c8237010c020809d8c02383c5848119143a2dd41fa8b21087634fc100809d0e2a0dca020c11b008609a43008b9100021d2c3c0804084ab051c9cb87630ec2076c2cf829d0a7e101c14440418652310c66480410a0e43e208dc11b171e2c3407d8b3b0006271c40c80371649046e021825516262d0408d805a84ab0004021878105ba4dfc08d821f8c02046208dc60100062dd44e38819006e2c82074c2331a7d010e00087cd01d2010c08d8ba901a22e5c58c8b5b15fe0fd4033873506e6193c32680d116b6271c65081fd17522bfc39a8a3d0dce2cc44538a46823703a4021811b171e2c3407d8a25169e2bcc03381cd99ba089a08dc0e90602010c08d8001043e20640e6872509ae10aa10fc157138a31ec10f825486132c4ca79893316a9087e33987ad0f8606f40dd86870d1610bc0c081b1028e27c208dc05909062ccc59f8b3b15d21cd41b98201163502fe3338076808703a418080bf16322c345818043162502fe00080bf172e096c6fa40bf81d20c0408d830901f6016c021c00104b602fc021411b8002046c10f825584b652ca10fc00104b611843e687810086091405f8b8f2aa62d845928af32646206419988a7139a27149f18cb7181a31ec5f8844b089a0de41bd8873063209641c788b903ee03f4172934f015d02fe00080bf13da33740e6c8190c0e3bcc39a8b64817f1a2c3c08c9d037a0ce421787ad28ee02fc10f8ee1080e0f5208dcb410f023884a1940e981d2055c00081cd22e2) (ReplayFast.packedGroup 6 0x100400a83210131012e4308c9b03a639fcb0a401182a61e5c43085770652154420081d12b220262002c01100be0104000800500962ea40688b19168e57cc5ad84830006271c40c80670e662bfc5b6879716fa318432081c9020a013c552835080970014008818b00be012c03581bf025e043c0a082b9066a024c05b87331032271c4e28cdb12260e0c63d8d7306160d348f88f6d03be04f4531409380d604bc025800502820f7c19a82b9021e06fc008805f008200043cb81190b92181410581270d42119c23481c9020a095c39a8087009e115c096893b036901ae025800500be010400086e70f9a120c0358a0916222c1421a8093160e1ccc40c8dbd138e274419786451942220454782d6812710d400085bf0e921e5c58486411f563b9c4f287ad162622043c08a1708cd01ae02580050022062c02f804100021b9c03580031256136c0fd8a2d16a62ca43f5890105bd01ae24186a900021f3427d879700d6025c00189eb1256024c5a94097800627ac19a91f11eda0c644b2860d0c823eac1a889df13c6009c0d5404b800a017c020805916062844599804b03d6206466e84db0fd5012e0ed8b02800b004404b8041000221840258ba9163203045b686030c162df457187310d42041443f80050bfe2cc403884f910fa14f49a7898f15fd012e008804100962c0c0648b090182337a064cb11039621840008797160e1ccc40c89c50d422fc437686d3160219c44d5853d15c9012e008804100be000402580c902560464060819482570864060c1cb10c20302064c1cb10c2025c2ea87970256043c35086ed0da619c48fa87a3064e14f406483dd00b635142ff8db709f245fc9a740c9816e021c06481f98c16049a095c003138e206439281cb10c21a8436986371a0607dc1e3404b839621840259231018316fc62d404b80b22cfc0e58861012e00043cb81eb10321a844e386d3194218dc33891f510ee1e8c19383dd018235144e185fe806f19c43d191f510c21f047e485b729020052008c05f0082000401b801101a2012c09740c9866a06fc08580571356242466d8913070636e41ab8e6b03f204f468d8fc0806747d419386710f46010c40387ff1c12574401986cb0f8e0bec0298499201609fc1da404b821e02dc39980591032271c4e28cdb122631ec8f88f6d00960504064873b0d4d012e08780b70e6620644e28bf100b2012c3a580871356015a008c037002218dc020800102562c645888b03160e1ccc1f388191b7a1db44e28b0516262fc443087c1285e0c1a095c037002218dc0958ba9168e2db41f5873306e500ce8fa842b29d225ec4038e0900661af443e85fe825700dc008863700820004095848306e61c940f58d0303ee0f1c10c41eb967e1ccc59a412b8c6e000409583eb1a060dcc0fb8725078e07ac9e7412b90c218dc0008b3f166a48c4399866d0ce247d440c83730f460c9c1ee80c10256175c29e81ed876a126a060c86103a640c424b8ae9085e468412140378002004431b803701a22c645a38d0303ee046c5d74037808200043cb87490022017c01b81bf025e043c02c8119066a17240f6814105720f7c105846908ce18140db82ff024e095c39a808711be013c27a84f31ec60054200818501820904107953a84af172419a88191ed6271c4e280cf1c7e0e0c63d86e3098e08f20f6c7490097010c02d4037808200043cb80110c6e017c01b8b1116062c242e4804b09062c1472783731dce277c38891a103d9012e000874900862c4a01bc0010f2e13ec354804b066a000c1f58e031a060d444f5837313be278c0fb8029006e046c3ef869300d61a445d181ab800627ac8f881ab06d501ae085860500d506ae4b188b707d60cd4344860d112e103c371831c82371d246754037800627ac0008797006e38e464d86871c1500de39a803718aa14341d78ae6809700040ed8797166e2cfc3a48043025620643028735159a06ac57440118236017c00086e70f9a012c0088a09163204bc5888b03160e2c143998435103236f44e389d1065e19140d6cca111022a3c8c64011823600445d480d1168e2db400187331fc50046025811b00be00440df810f0282016415c80b7066a1ccc40c89c7138a244c63d834b035a3db48f88f550c3204f400b836a8023012c08d8011246208669e781fb8006271c40c81eb8e66108a008c48300be17bc06591a109b60d5c1a888fd192231ec48881e70c2a184464081eb167e284459980111635012e08d805f00820004430804b160e254c2f582571a7a13642a182191625012e02088610236017c000804b16da182c3018ae316fa095c69e87310a8608645d7404b8236017c0208001009602dc0fd82558c0604620fdc8610bd6095c69e84d90a86086402d404b8082046c02f8001009648c400189c710321c94021909c8097218400085ef0bd6095c69e80cb10fa136400a8543064207ec10c8b41066a000c1f5804b13d63dac3b687250ffe1eb417d81bd21f61a1c7ee85fe843300543c0949a83f7218400281d310fe4bfc36c94e9051a1f9439287670256206208dc04100021e5c2df805f02a607ec58c812f16062c2458284830c8210d48d3811b079101ae001892b066a2d2c50e8ad3086a01aa0fdc0010082054c3cb805f03f62ea40688b472be62df45ad8483000619042078dbd12121c4cad18b3083f7))))) (q (q (q (ReplayFast.packedGroup 6 0xbcc3eb414380be00140e2801d01c700041258461000a18043038269144e55345b28b6910321ebc1f080d9939a27141698e2718f61ac415a405f800a071400e809700be0b2c064c10f01330f840894097803a00145888b01162a2c0c22283e080bf00140e2805f1f362cec2b38b2480bf00140e2801d00021804303805f144e109459a405fa8da4dfc80c85668097181c07d4005803a0012020cca1202a44340ae40378c7a2dc2019c7492046135c28581850a4e16ec204400d9a3a06f2002c03300be0104000804b000a2ea40688b1916b60fd406c80d10b7e1d243cb8b7d0c820dcc302873515c6076c57f4005801a00144b68005001a4f3c002800d0066017c0208313012e047440c89c7194240048758036812f05f46164005801a00cc00280410002025c0978b11160e38c43998819138a31ec4de8b130f5a1e04546947701c5025e02080010066025c516810f16a653dc59487eb066600fc66e89a5019620640fb85ef0e4a0f1a04bc04100960004006803300be1b9c3e68097023a0a241d88819138e271466e8ca119b631ec2098f6d01320fd443581fd028618dc3228a410bde291c57380cb03fe0d7204cc11d103227145f88c7b139a32dc02a818b16922c7457588a704660a94439808b071e03d4b008ace812f010400680330002025c04c82ea801b012c019800500be010400085bf0e921e5c0648e3903b60032064c04100021e5c3a485bf009600cc02f80c9051204640ed818e8193010400087970e9216fc0258033000a017c06481ab001a309a0d5cb0903b65462064c04100021e5c3a485bf009600cc002805f036e0fd4064800d035619041b9806b8c0a06d2006c7970e9216fc35081c9020a1b442ff800d060601ac03c851114761c2a064c7970e9216fc0ed80c903be17243028a01107a2b2a0efc3f515a628745908d3f08761c5462089bc81930fd440c83730c8203220edc6a10392041402786d1001a01aa0dbc6a106e22d2c3028acf0392041436885ff001a01ac027851115d61c1c39a812d8eda0f9a035cf6304ea04b2025c03300be012c5d480d116322d6c1fa806b01b32db4399881906e6271c31b864119b62df42f780cb06dd01ae0688b1916b60fd402f804100021e5c5be864106e61cd457f80d9175d012e002804b00d62c1c4a980410002076c589406b809600cc0db806b145a043c5a98b6515ee41cc66e94f70fd501ae0db804b0066001402f8041000201ac05b825503b6016a035c06b185a047440c89c719b633740ed8b5507ea050ca7987ea83b71e043e081df151a038e93c9281073a038a035c6a90216076c03586412b120fd41b9860314f5076e43f82a703be2d541fa81db0e6620641b989c7138a191466d8c7b02860ef419541df8f8251da0dbc04b008206dc5b293a50002025c9e741b7809600cc02f8041000206dc0a080b70e6620644e389c513a2336c63d8881077a1cec3ea88c311e607e40a0824b0d521f3408580970716015c08c855f0666227c0e041b782fa30b40be8099836e026430581db94322c7c21d83f5058233746a68d3f103218dc38a8ac081330fd45688a0115961ccc04c8d4c836f41e4567417d8002025c01b85c90c0628645a4883d163d00de5ae80370e663a9204bc17d0cda19c429e404b806600141dc805f008200043cb804b141204bc5888b05161219042e4809715ca1cd4033837307ce271c4e283f707f225744ab8c7b077a3db439d811b86560eec2ac854f117a0a042f340978082000402580d91625012e02080010f2e00cc02f804b1c72046c144804100021e5c0d580970c0a20640dac735158d06ae5a58a1d1a95046e06c8ab101b21e5c5bb40d98e9216fc3c0811b0f820aac3b08801002a163c1358524819328744e389c513a2328463d8881082621ac0fe83bd0faa18dc322876d034e2ddc55c82ab036e5854368404b808200043cb803300be012c0648a2d021e2dd45a98af70c82267c59440c98002010402f803300960a24000804100be00cc025810b0f2e1aa403585c9012e206439a8aeb140a20f457340978c82271c65091d10eda116c08d87c109e101ae5a58a1d15de0fd439a806706e6271c4e289d10c8a336c63d8881077a1cec06c832a8097042c3cb87490b7e13ec35488df09ea00540258ba300b601ac19c8b5480d72d2c50e8b210c1a20f469f89610ba2173c11b848e80971e041554037969628745208b20806700cc002805f008200dc22a80930192318201bc0330002010402f800500222db48c5806b012e00dc5d740338096001402f80410066115404980c9185904ae30580b681931a840e58861020a470c36981b50b7a05ec20040938d42072c43086ed0da6573c8e64033809600140208001006602dc12a82af0126016a019c04b000a01040008033185a21840e982f7064239fc70083dd1a0a3e1c39280998c6e0dca019c04110c20004157806b012e19c48fa80330f460c9c3928819138a31ec04c81ed0d964d0c3d689bd085e3fc204cc86103a657bc73f8497002a585418d4097855e218469e85ef002a16c419095451fe1024e4308781047e010c01b87c128ae1b3c3fd8bfc80d70abc430874b040a00cc69e85ef0b62576a025c0410002001402f801181821d244308153002201ac028850d00964914240913a80d7054c3cb87490b7e21842928f6309ea) (ReplayFast.packedGroup 6 0x5440428ed10c761c8c07182b0819b2f4c4e38ca1082608e44e28c7b19b61cb417487af26a206f434980cd06660a946318a4c819b2f4c4e28c7b139a303465b8e27141a2b9c14c8921039102d65e989c71942104c11c89c517e227346068cdb0e5a0ba400086e7049604d451e8b3106660e0c0668ae3016a036451940b5855e02d2066c33305321cb40b380cc816b175412586e7021603e42178a3d16620b1417e833311aa22c41bb80b5046e08241ba413584962f4c4e38ca1082608e44e28c7b139a30347138cdb0e5a0ba41dc86e70d5211843d783e126a206f43438693036e28345958a07026a0fcc18281f103a61db42ce86030da20bbc8fa8268836f2f4c4e38ca10472271463d89cd1c4e336c0ed41358e5a28345658a07046a0b8c06686e104e503e60e983af061d01f600180b900be1aa4002869901f228b45948ba9066606dc0c78af7138e27143a188a7045e328466d8c7b17e20e6c1e6806f085e2e8c03f8b7506a606247b0813505e615cc92a876d29c614e492283d300fa0f520dbc0f90002017c0db80f90006000402f80e9174503e602f869900060ee400080b908c21cb45e989cd138a30345f880f903be2bfc59892b904660ccc9f180f5033605448e441df97a6271463d89cd181a1cb41dc86a908c21ebc1f082d3085e025c0f581df01f9025e1f0872d0f5e0b4c0cf8bd3138e328411c89c518f627346068e2719b60d4c18b80970666112c631886f02fa08cc1bc41eb833e311c5908379089621ba0efc65b10fe4bfc1098ebe81f302e45e989c7194208e44e28bf1139a303466d872d00be000c00086e7049603e451e8b3106660e6c5d780e901fa2b8c5be838706a6062416281672c3103e61258bd3138e328411c89c518f627347138cdb0e5a0ee435484610f5e0f8416980f901fa09a41a98317012e076e1998c6302f9025e5068189012d03e612582390e5a11841d780e901f22cac5188b7707360d4c0be41b795b603f441c418984720d4c18b8298812f067c490897903de113a001c003012e2c62001c0b900be06240c789c7138a328466d800318f62fc411c8c65167e2ba439681b708260ba414c91a1163608cc9f1808b168e066c7b6822f0775072639687af07c20b4c349844f060a08c40f8863b0a061c8a0dbc18f138e000c59f872d15d2271463d89cd181a1aa45a387af07c20b4c0cf91a1163608cc11781b586f221ba0c7ca5d17a62bda0c4c0010172017c1258189031e2cfc00189c7103253440d5ca2701b238e20c7d1a108c21cb45e982e9014e271c4e689c51942336c0018e2718f608e46328b1b168e05f639687af232e05f20c4c24b0172017c354846103122ea459482a1167d06268d080050e5a2f4c05389c7139a27146508cdb0006389c63d8bf10472319458d8b47232e0d3c1e687af10de0b840be414381560d6c00a40fd8cb6142c0bf40e9875e074c142878d218626fc203818881b30ebc0e981428173001458a805f031e280c06c800101722b7c056860b16d2142c811865b0cda19c48fa8d011fba4acc2a18681175502e60028bb3021600145d28b15031e280c8e789c517e231ec4e68c0d196e271c4ab8cdb01b22bec39a8001146a017c2308bab165a09141998233114e4f8c1cd82a5079a022c1bc831906d60eec43988b911120a6412e8259009a14140fb84fb23be1c8c17281a101fa203c42780e90172081a0c7c01d000a2ecc002805f000202041d781d3162a2e940c78a2710fe55340fd807500e20c8c40c8b43248a12444e2842f18f60d2486182ee831f001404083af03a606840a1c74d0732107207cc69903a6196c43f80ab0da218b42fa85870029020656f80ad0c16289c5b4405f80be02041fd40cd858a0ab446a80cc8103017c002846111ae050c0408b0d144a2e3c5c9955b164a2bcc9918ad717a60ccc3d588a727c6271c4e689c5014e32846068bf106f603e407b81511b7e3adc37084a1055a1dd404a855324a9020623081430c120202066c209019a12820b3c2371d6e0dec07c87b28287017c7678005038a092c02f88d708c2050c5128f9b171e2e4caad8b2505a62f4c1f08333033e271c4e689c50896029c6508e2718f608e40be877505d2371202fc16700ae017c0978a03010e001408791cf139a30340898333138a2fc4119837b01ea1cb40e283a105a6333c391416780be042c230808081c7140c3eb40819e0e001418081c501022c345128f9b171e2e4caad8b2515e64c8c16991cf07c20ccc453819f139a271422580a7181a31ec39183790b160ba443740819e0e00140408fcd17922c4458a82d31efe0f844e680e313890206783808102ce2ca457b833314ba1d0c11780a7138a229c63d81d504f23d843ba864d07cd059e78380050e5a473c3d783e1139a271416980e39c4e303463d868d0d1e1ebc30386b1060a0ad41b58a070466250c15840819e0e00145d28b2d15f6473c39a833304664f8c4e689c5114e11342258cb7181a31ec1bc836b10e62224040825c81b32e945a18afb0e6a1eaa02fc01d0496001423081c500be0e8407d810f02261cb41f080d91031017e02f8005038a00740b380e31619059e230805f000a05c40e2801d075e092c0a18a251f362e3c5c9955b164a0f8440c8333089610bc4e389cd138a029c6508e2718f608e40be854902ce20720bec299113a)) (q (ReplayFast.packedGroup 6 0x26ac593409199423ccc0488b8f165200f40329015221a0cec1eb868d149902466508f3300822bcc4d58b24811700048409543138e33c468889c518f627346068b3f16362d1c5748b3b167a3ef40ea83c113ea193c1b983dd07f22ccc98693fa8063043c02c80d1013603ec02b82cb0e5220644e389c518f62fc40dd910d0c12001a012c24b004a021401880012aa217f4542872917520f945c78adb0c9624d2018c00107ca118426d88191b7a271c4e289d1065e18dc6788ca118f62204688918d08ce11a48be855b053208f46cb40258062029c048808b0e4a2ee4aa880250b69022e40c89c518f6022c5d08b8d2b822c9a045c819138e33c468889c517e231ec4e68c0d01160fb41f780b517522cc40e28b970db60cec3e68065010607a415682c50cf626b40f040b5858e2e3c345803c814f00045a98b5116b629b450a8b1d0e52458c19d8637014e0fbc1b9409180020244aa892ed012f198c6704091800220644e389cd138a303404b92ed00ea198c29c809d005e0244a4d409799e234449808b9b18f6025a053c819138e328479989c517e231ec4e68c0d0082057411d8b248063018c1fe8b33167e284458d8b4716762cf43e686db0e52206403289c7139a27144e78cdd19e232844ab8c0d18f6260415b83c303aa27d40af864f06e609941ee816b02ca09dc053868b00620fa2053c00107520d84976853922fd0276331893d04d9025e6508cf117462ebc5c882b70081022e40c8373138e27344e2863d0c8e303463d8b8f144a2e5c1618b8c810b0ff459f8a11168e2cf43e680de80c70d1c000403f937e18ba013c5610bd500161cb801c8007191432381a70fe2038a000c00500062ef400086e7004e034458c8ba9176628f45ad8b310e5a486c1fa8333138e27344e289d114560dcc87880a71942389c6068bf1110208e40fe84370eea032415682991d6e234c1dd8209046615d4855402780062ef401386a90256021405a80cb0116032c05a8003177a021409580010dce009c3548097145a2dd459494f70666290401f8605120236bc06782df1afa018c494409787ea000c5de87af0e5a486c69283e1013a0b4c1b989c7139a10ec21e86510ca6328466d8e27181a283415682990b1607f446986250e3a42ac0f190a28117000c5de800516a62c748378b4b0e5a159c0458096819702d40018bbd010a04ac0028ba5146a2d5c5bc81dd165902d607285d500062ef4042812b0002009c35480b5013a28b45948a41007e337406588192046534204ec3f500062ef4396921b1a4a0f841b989c7139a27144e8843b1942303463d8881141a02743ba81fc81cb000c5de8085025600040028a3501ca03a45138cdd2a9a206205ac003177a02140958001004e00140dc8b5316ae2c74837872d05a602d4343865b144241d418a40c99a8e27e40b68298813b0fd40a783970f5e1cb4195809d0a3a0c3432c409d865614740538811066e09cc1e18ac2804f00140e28003177a04ac0428027144a073409d4027800a07140018bbd010a009c04e4085800600141c580c8804f03e400281c500062ef409580e5031e271c4e28cdd1942336c63d8239004e0c4411388850d1e02148cb8397163903e600281c500062ef40958001144e03e2095c003000a2c4471883e1162903e60018005038a2ef4aa68819138e336c66e8027044e181c16040e98006001490787eb16ad038e47482c8811b19743c5808c81c3033407083890d01038606680d9880a1682066c699137e09b42c940b9889209ba05ac3331032029c4e389c51942336c63d8bf10472009c20c83cd0039022e32085c910324d444e389c512ba328463d8bf11a1e062420c83cd0775021613c83bb0d5a0a6200ed35105d22932001c003010a021c0028113021e04bc00e8127073e2f4c4e28c7b139a303439681bf0742034416981bb033e015c5f88c7b073e0ccc119898506f2022c07b828a810b000c097801d024e0e7c0008085144e04aa042c12700bf181408c401d800a000c089812f003a280c0c789c517e227346068087021e1cb41d080d105a61a1c02b82330332022a00ec00301a2001405a80850226043c02f801d07c210bc05c80b704aa0abc07c40b9944e036205ac01d000102160018059000a000c089810f003a015c5e989c518f63c8c068407d8cae06a409e848e8007007405c805f0d521184002807d14122f245888b1910323f341f089c7139a27141698ca112ae389c6068c7b033e000c174935116020a9475b83bb06d619ec4a5807f00120a646df86470dc20dcc29681650345002640c89c518f60a941b4894f11e60eec4a5836b139a303475b867b05d2389c4e3895702fa038432387d706e616ac0b2831f03460024296407f8eee1f4c1598088800701f458880b900be2c640028bc91f9a000c1f082d3033e20644e28c7b139a3034354807f15ca2c041528233036901fe1f0842f16260b4c343807f1612000407495188053050c14b89be804f009c0148375141901f605c807d010a2ca45d480b5250a017c05c807d010a2ca45d480b529a206ac00040b5866620641749351014e271c4e28ca118f62fc411c9197079a3d82042c05f000601f41dc80b90d5211843968bd305d2271c4e689c51942389c65b8c0d17e208e420980b5019a2bfc95c8a3d166208cc14c833306ee24844a0819b08a2) (q (ReplayFast.packedGroup 6 0x2bb44d58b1e8177038c05d800281f3023c9d440e580020eacac340cf8f5e01fa065c00109ae142c811809701932a0c31b812c8177000405895c52502087420a8487159a182c59a84d72a1e2d02058c001167618241b68acc814f0f8440c8dbd138e27440378ca111024634052d17d010b156c523406f886a0cba020c493000100c632983ef10ed00ae00083a90d3244d47ab8431137d000e00180310056136c0208b9917422d4459e8a2916e60f840538b9d0e4a4204aa88601171a00045b9860501762b62020c0310056136c001804117522df45a38b5b16621b6c39483e50676103c40c89c7138a27441978cf11942244c0098bf111020adc058819703ca3c02020c001006200ac26d8003010a01045168b2916a62dd4052872517724204aa8953f0b7e01bc06480bb906a237a037c6a916a60f9434c809113b224a49da8069884211a2020c0310056021426d80030e5220644e389cd138a33c46508c0d18f62fc46888f3300d2032c020806f0122029458e408589b62cfc5088b3316361ca4042881900da08cc35c89c7139a27141978267181a31ec5f8815d033a178a018c003021e0164068809b0062046402b86db0e521aa419d8819138e27140f485c9012100ae00180cf0d5200ac5cc8ba1167a28a45938b730176271c4e28c7b17e2032c04840bb80022064302955100722b62048c445067631ec5f880bb1bcd00ae06786a9000600ac5d48b7d147a2d1c59886db0e52024419d881900421dbc4e38bb303d21724072402b800600ac074c00116ea4f3c302803915b500f659f8b29088a0cec63d8bf1007a02ee1eb81f5017500ae06786a900061b6c39484fd1032271c4e689c519e2303463d8bf11a2201a41e180f9058e01bc015841f088a0d12015c6a90e5220644e38cf11a22319c163802b0042039607280e91859045e5658123046e39ba037cb211ac20cec11d806e81f3000c07140e980021a6443081d3075609f436940e580021a6401088610b7e03040c186d70106122c13e40e380022cdc918860500722b32067c0010006011205dc23b10dd029e1f088191b7a271c4e8832f0ca206b2052c3e5103236f44e389c513a20cbc3288ca118f622047998f551c36053c55f846681231b6c3948819138e33c48ec83e70c8200aa041c76d00421f04401402b8e5220644e38cf10db6328415b89c507ce022491383ef03ae12f40d385db082d00961a086010685000e0018025021e0164068808700ae0b2c9e540258006420440c89c7139a27146788cb7181a2fc46888025175246ec5988b4717422bfc3a280cf08c20cec36d82331f7a307c041837b1b7e07a42218583094e02ec439836b014a1282012c003210220644e38cf11a2227145f88c7b12263284012802b03ce029c07180cb01222ca49da83e50c2a39aa053c00106aa1eb40f386872102571432d85eb096e029c18a826d207e31a424983f1042248ea015c003210220644e38cf11a2227145f88c7b004a0394015879f0172032c594803d0676276c34883d708f900ae00080e508c2271463d89cd181a32dc4e38cf121020ff459f8ae9167a00ac58d87cd1b9601a47b682331f7a062c0608acd10e60e3c59a40e58002271c67890810cb61a642f785eb096e029c18a826d207e18bc63484932672084414a900481c742044e38cf11a22271463d89cd181a2cfc5748b3d1666319c0348fbd065500ae00095c507fa21845a082770f8207cc08b875480070094001810f01a2026c36d872900b206fc3548819138e27344e28c0d18f62fc48f883c300ae0cec6f38e6f047607a411b802a816b000410b820d23ea1192045c0010652372c1d4932506fa33442de866d078a375c0e58d3d26861f1c13d40038002009405a808b2b8a000caa880d3054e01d4976899109b6038c4218ba881c7206c04880c917322c9c07189df13b236bc63d8e6f0e2a0d52071ca29197246343238645148d03261f2872916522b6c19d80c9121224ac6e88f4681930f946508913197246340cb86e90c2e07a2048ca1516a60b1c5a84003804a02d40458819138e27146788ca112262fc468880c917522cc45d0833b0db60e0c15b80cf17660244ad18b5b046e0f940018cb8819f21c43b7863704a102460488000819320644e38cf11a2227145f88c7b004a02d4045879f01962ca4064833b088a031a065c0b9058e3db45938dad067611147378007070611ea064c00118f657145a9803d174a0ea4430868717ee419205ac00104960ff459f8a11168e2cf43e680df0e522ccc048c8191b960ca44e38ca1012217ac31b91f507ce099420a876d0bae09c2048c0010e5220644e38cf106520ea436d84b7244e1be43b6802103ee3d5c13d903f04520bc44a492cc8117000412580250cb6458c04580911772071caa840918002196c2f584b722c61a6440c89c7138a27446788c7b110202445d48ba1244e1dbc18a8bb3038e40fa048c65b0bd612dc35480a701220f947aa814f1c3610d4233858505b621ba053c02126024b8a048c0010cb617ac8b18699062a09b481f92ed038e4bba045c02507fa02140168b32804b00c401290812a86271c6788d11138a2fc44e68c0d1942022c0488ba916622e5c5d08aff0e8a1b6c19d8065202a3ef46df8c1f0532160c3fc4091a102550c4e38cf11a2227145f88c7b139a30340488b9915ea) (ReplayFast.packedGroup 6 0x4025803d8002001c001803d0f9a00c4003800309b6016459f8b531652010c1f2833b00ce2dd47d580c713b1019e19d879716ca2e8c00087cd19da031c57b89c520e5016600384db0062000c05380a500b20f94033806f103203944ec961680cf000405283e50f9a1b9c676808d00ce2b9c577833b1f5604244ec40598002000c00384db014e029402c8ced168102960528000814f000400384db0062000c05c80e3014e01bc40c872501ca27648c68cb90eda18dc4bd957f07a1029e00086e70f0233b471080171032029c4e68a0d1432281465b8d1681c72d040008b1b142202e400384db0062000c3c08ced1c4210a45748017166a27149f186b914ae31ec4088813067a0cfc1ac87bb0e7625a205cc001000e136c00180a596662c7419d93e315d633b45aa406f886a271c4e289d100de328463d8881231a32e47b680b923e245f42ad93e0811b10d41f289c713a201bc65088811f56463465c8a1d01490166018800714222cdc2148ae90c8217244e389c519ba1cd41b983e712ba31ec1fb83f91eda1cec1de832b063225ac2ac88c1135e04fa018c00700620164042cba9147a2d1c5ad8bb30e5a1e9c5984059800200c4003800309b6076402c8a2d167e2ca45d2875b0f4e01a60c7954d144e364471c4059800200c4025c00709b6076400186e707c22d0c51a80a72a9a353c39a8bc315f636446d140318002001c0018031007b2ea45a38b3109b60cec9f18aff19da2eba018c04b17460004025805916ea001c26d80e30d521f3400186e719da2bdc01e8b53167e28b44ec8929276a00c48c691830109012e00380e300b21a64046804b0e6a03944ec8929213a001c26d80030b7e03e407f83e500d232e207fc00116962bac3028d91159d03e60008b3715d218146c88acc81cb31ec5f8835516aa1c545a080ff1655023600080e30d32001c26d805900061e0467680e513da36bc66e811710321c9439a85c70c0a165c2df808d158e1cac03b40e58d321aa41aa81e703ea1eb43dd859f0ec61d8443785390a7e062c00a924d052226fc1d980768097001c00186e72842012a071c059260e001c02c804301f21cd407180e52a7903e602c8c43000e016440c89c517e20394abc8601022d039600080031b22332202cc001000603e40008007000601645d48b47172e2cc426d833b0c124f8c5718a9115fd016600180590e4a4784071c001000e010c39985c716cd0166003804309b6055c00186e71032271463d81bb0f5a19cc025cb411462029c5aa4043967e2d4ca5b8b8f07ca192c12791a6800f001c08780d101c6001c001804b02320be402d8603008602da025c003029e00040038003020e021c02580d100b2043c07d868b00ae26ac6da8de68097001c068810f0096038e08982cb07c101f607283fa8097001c001804b02320be402d815b0329012e02d8d5d1c4202dc0a7804a800f000c0038ba9147a2d1c071811517662f4c39689c705d232844ab8ffb023a2df432085c9115200c46b182ad16620cec1c1822b021a1b8c09e807d0afa3f4a08ecbaf17522ecc39681c50246024600095c5274602440648756822b001c0018115260e2df49508043175d0456003800301ca053c17a40e381c6001c5a38ba917662f4c4e38ca1000604545be8031147a3fec1a9829916620cec4e68c0d023a2db40a88aff09d223120a8c1c50d3204c432e826d175d04c600092631b99047600080391229045600081c501f3288432d916302fd038e003800301c62df416e930681d350ec00040e38002041c0a78ba915fe1cd407280bb8196355a048c4d900ea1e2c06980012b921c3410d875680a3000426c84d10e0603e201fc0dd0261001e0008003000e1c9405d8001007e001c3928003020e005c8f0803900a202440a985bf00863d8c293815108021c140c293a8807f00040038725000600fc05dd54d23c200e4074872d015902be83d8afa807f000400387250006041c00b820123c2011200bc11d16ca1d1c57b4007817620644e389c5194231ec5f880e3007e02e4057834f0d22059c19d89db07ae3d1c003901906d20dac08a80f70b9222a400b847c82cf28343cf8b2c825f1a2c59240af800200fc0718819138a2fc44e38ca10176000c0838091015e014408b91d1025e1db4616815190c21d242df89b30a66149419087ca825f010c616411796ea35844db40438e92030402140af800220644e28c7b0172042c1d5850d000e562a048c045000100fe00080e31032271463d89cd181a389c4e38ca10176000c08b86a90d320244097834f007a28345968b2123e21ebc1f08ffb06a622a40188b2b053214843128573078638b43eb86e10dc61db417f848f29c6150429c80af24c6465461787c5007d04be40c89c50176045c354809101c6000c100958a800f27145f88c7b138e111400389da825b0d84000411780020114071c001103202ec001812d025e57149408075043a10540a780c901c62e94516879e81c720644e28c7b01ca2fc44e3811702a2182c07140c98002135c28580c9204505466c98000829f0004ae2928100ea105410e88610f460c9c9a782d105e24ea44ff8a832c2a30fc2f48d3d1aa24922097c9c518f604bc0bc834e826b0004285856f12ed04be000800301ca041c019c0510066355a096c00301ca04ae065817f1aad048e55e800081c7)))) (q (q (ReplayFast.packedGroup 6 0xaec00183b916962d4c58e88750b920a947b683e902de059434985e7034601e60bb83ba80e3000401a801b0072007c0758001178e000caa189c7194217bc31b91f50ce219b4132840b052e0f4caea807907b21f7474381590a8501b6840864106e2191450e8aef16e604245ba806580da0efc195402f805e000201cc01f006a006c001803f178e000c8409543138e33c4650803910ee013e13283dd0053051c7d6802907b100e60008637007200be0a3802e80732e6c010930102aa2dda00fc0391886007c01a8039000203ac00185ef179a15ac20493d509ba01c4539401f8072310c00080350072006c0ab80eb0002000c2f785f10cce198c26e93d500ee007cae1903d0eaa409201cc0350036000c01c8ba12666271c6509307009e00fa01cc0350072019401b801b178e4204aa182a306e6271c4e689c5057633c46068c7b1a22061c06a93410c021a4c7078b8f011b0fe40ae406580362f1c0019543138e3284027c00101d617bc5e6863709a609948a8840927aa01c40bd91af044100e600d8035000600fc8408bc72a86271c6788d1113a222044e28bf118f627346068e0f28da10ec0e1832f03ea013c01c860123062e349048b8f233a06744fa404fa102550c4e38cf11a2227346068ca115de2dcc5b88b7500da0194935886c807f000407591630be2199c33184c900ee4f5410880f30db900d60008035011a264408c81950002000c0468991006a0eb4027874f0b7e294446f94f90a4e01dc257805b084e15b48aa8103007d023601a80fb079e00040748035800200d44c8808d14665544000899104961f3400d81252002447440c89c719e24f3c68880de81d303ec00d8c1d043d00be01781430a721452046c08d006902a634c862c811b00044c88122806b00d40468c4280ab00040a38054811b006c05b40358002006c60e93070002006c60e824b0f9a00e401a4055853e46bc8a887850c5100e63e68e0f0c02052c5128b8d01be2e3a01ac001003630741258b4b143a2dcc590838d01be2dd200dc001000600d405480e9007253d484e8001080655bc02a83ab0eae006a01ac001000653d401a81190072065201ac001015200d400194f5007202340d080ff0c82180c098887116c503fe0318a1d15de2df45b9811f044502360008035000603a435480a929ea118407f808c814f029c51a40ff800202a401c8150811b31ac50e8aef16fa2dcc08f8b7916422974438876f138e27344e28cf11942244c7138c7b17e23abc031808c81d3000409b8002806b000400194f504d200d40a880a9815203fc02a8001000653d42018c4303a621840748e7f020a0bda054c001000653d41d58403006a31bc62140458002100c054402b92ea0002001c003008a00ac5e34109821a2d2a015c045000600ac92d408582120e141d28394805700040018045023a136c01584f703b20e341a28a911b2238cc04241178e5a4a12022c003022e011477a41178002045c02280030072047c301813195da0e4458f411f9ca22bba00dc00103a6165c8a7801b0912430caf0408b823e022a08bc0450006045c77a411f822a50441d3811e822f0db40004045822e054c09a8c2d0006011408b8153026a0e0484e80010436074c098878b0e1a15942b584cf0da2058cb0a829b0449054e00081170056000c0998343006a0546301813f86fe2db208bc0450056000c1c081170266000410d836501da4a0403a92ec827b18141a140458056000c02281331aae04d6000874d17bd04ce1a2839307290116000813315220112099c001005600d40e283410c0e0dfa097d3ff0001045604383a7024d00ae0158003022a2f1c92d8117024b496c5e3812320020e34ac541238002237c3a78834822f26440004115822a045a08ec141071a015a08bc14b00050456000800324b62f1c60e8765085904361d18aee82131aac5ad410782820e8c04340e58ec21d8c16a85390a7e3d2495d40b7824a0002015c02b000602dc093839300ad02de01580ff016e0394015814901ff00e4000409795b60e4c594402b8002025c4308003070200ac77a8e550072074c02a8133020a0bdc190849b09320f74931842f049a3e1a045caff074e2b8a015c001012e000c1c08107005603fca2a808b02124a5c006c641065221842df855101823d5c04187ad001a504c343842f0d7e44d2084cb2107262b4a045c00101fe0ca443095c5016a022c13d931f155a072c37692ec81ff00040e990f318de03fc0d9845f24c616f46118f868057025c00183810d3203fc0168c2d10c200aa07fc001134631ba07ccb2507262b5a058c7491d51025e00080b10006025c77a8039292d025e00080450006025c1b68d56812f0004194838100721d3ca2a92ed012e16ec26983c51e8a20042f585f10f5a18dc34a83dd1abe04bc6f740b181624dfa072c0010c06182c08c8dcb024d038e39d801c818f0004a87938481730004a878a83017e17ca053cc792b7500de3208036814b2cb44388b26813311bc000408da32e091a042d57b169501be14c8a9880d3458c00040679032328c15f4059944e04d4064404b800203ac8114043842a310a01ed2b1000100c639a8ba2800f18dc1f34003800e00c408780d1057202640008031000e000c16c8ced00b500c6003803d010a000401e80310006010c5168b3f174a1e7c03488188087) (ReplayFast.packedGroup 6 0x198c333810d011a01da012c00f038a0094025801b178e003c05b89ed19ba063c749813a816f006c0078e0f28da10ec0dd90190c023e6a012c04b004a05e4621404b804a006c007816901d6012c0c585ef178e466c3ab86670c6e0f9c3b6814a804b004c00780248027006c007800301d602dc2f785f1002615ac3b682e7020a043467b86c080c7018c362400199ea00020c9c695000106364bf8000831708540004189844a00020c3cced00010616ab7800082ff32b4000417d86fa00020bccd91000105de1e8800082db0a1c000416b8bf600020b4ca910001059e888800082c749dc0004161a5b600020adca750001056640f80008143028400041578b2e00020aaccbb0001054e9d18000811f023c00040dd81ba00020a8d5c50001052eae4800082934bb400041458bda00020a1c6270001030e0618000826f05840004135a07a0002098d33b0001049652880008247018c43a40ef81de000208fc2710001046e4cb800082333784000410da7aa0002084d23b0001041e0318700820b45440004103a2a6000207fcef7000103d64dc800081db03b400040eb81d60002073cbe7000103961b3800081af0d8c00040d58816000205ec40d000102ce2018000813f0d7c000408d843a0002038c2110001018610b8000808f086c00040438752000200cc3ad0001004e00080eb003602dc2f78bc70c6e0a8a007c0130006003c00c80550626000c00780130032006c2df805b0f02011a00cc013001e0be402581488027000c007801300322db4021860300aa2df2021c0130032534a018c157028e515c07286c1127a1d7c1e540198026003c00c80170062004c001800f00321b9c3e6804300aa006c5e38819138a2fc463d89cd181a013c5a58a1d15de2d745908b75007a1cec15282332472307c408833f02d1015600080eb179a21fc26c9310808700c4009800f00860002018c003001e006400d8bc71032271463d80310d5201540dd87ad00c22d5457c8ba3032206ec0fa87bb165621bc0ce86b880c351dc0664055800610bca79814721660332018c01b001e004c0ab8031188500f6a978b4a806300040018019003603ac5e691630b82199c3d1401980020eb401e40138002003c00d80031b22012c5e380130b7e00640188aff16fa2ea4320873507ce1db40238bae8063000402a8019002616fc0078d910036000c025801f00c227ac65091d10eda011c01840698382064c0c68202808f00043a48d910b2e0914034936101624cec3e08077028a011a030c001001e364400180550036018400985bf0e9206ec3d68069006300c457c406980021e04a2b8597258100fe03186410b92000c1dc89c719ba257465089571a1e47447d58261057600fa030cf1d087610cca7b40558002006c0078d91178e20644e28bf118f6006402586e70f9a042c0278b4b15de2c845ba873b08760a9460f8f6d0dde1ae2027c0631032271c4ab8ca112ba337400d810b00060ee42e486411a1e47447d582bb006a098401fca4712d615642a785e7050202cc06b40399032271c6508261138a31ec39d91d11f560aec2e4864112ba343c4ab8003077210f4a7b8f6d023500d603189c7194247447d582bb0b9219044ae8d0f138a31ec4ab8cdd00060ee458e8b5301aa0fa41528f6d00c21a4c1dd891b07fd00660098019001d00be4df802e803300042df87490d321cac9b0933700ed004e007804b260e0004009800f1b22012c00c801f9efa2bba00cc0010026003c6c886011f41004e000800f0096000c00d8013006e055c6c88bc70e9220641f389c50eda31ec707946d087606eca0387ad05a9004e00081571b22004c3c08055028e02c407280dd152e1f02009c0010e924d8499b915100ee05340739195218d003e00c801f0232065400c801f0232006c04d8035020e021c2ef89c518f6271c0688141021600e41c5805703ea00fc39d810f077a1b6c35c83190026003a01fc01b020e021c2ef89c518f6064434381bb0f5a16fc395800100ae021c00d81410006043c02d86b900aa09dc0a3859f01ea51f201cc01905f2007e000801b0032026c01a8107010e177c4e28c7b01a2000c07580390032052400080eb0036006404d8035020e021c2ef89c518f60344001801f00730e2c0dd87ad24f251dc02d401f800600fc00d8019013600d408380870bbe271463d80d101f60e2c64e4019803200e45198039003600d400c809f178e20644e88881138a31ec4e68c0d138e328400f86a9009e01a41b983e7057644746788d11003640049e7873b011901a600d810b0c82191c1b88645143a2dcc59091730e760bf40d3843b038623240dd81c1180d013e04f801b178e20644e38ca1000601a4027837280d3000c31b802f213900e6000801b006a006404f8bc71032271c650801f000603ac03480010c6e47d4132840b242a1b0a00cc0350036000c1dc84fb00722f1c03880ff147a2e84774933316b62df44e389cd0b9219046508957181a43141f382610ef200645d4874505fa250436d88c107c607a425280bc81ff13ec3e680e980362f1c08590812a8601b44e389cd138a33741518cf1196e303463d8bf11a2203a45a88af517322c9c930873b054a3db421d90ef0dde4672074c01b178e0dcc15d895712ba042c3bc80d50e760fe400c815d110e53dc57b82a9009a41840dd40d580c6)) (q (ReplayFast.packedGroup 6 0x661298018801f000c0228007000a3bd4aa189c719e2344423083b9001e18dc15183730eda0064542801d0ef2057c083401981260064011401d800a000c6ab840900ea15842b5915502c50066430825e801f000c2f585ef01da09dc0068ec3053e02843e0400d82fe010403b82970821001e0078005000e04f41ca4007800e003c12580050f9a496c9aa89c719e23444006800525ca18145718ad901be2b6a006c00515a62d2c5be8b73009a2dd2003c003001e09a40218005000e3324616860515c600341ca400788c2000c0078269000e00740028019260200840078005278a025c02a809513be34346d286f5096e332401d8c2c80ab000c13480430166001431b864901f2218408f8699015226ec94981d10c5e0054078853102850076980802100060ee440c83e7138e194c3288cf1194234440448123056e2e6a003c003001e09a402180b3000a007400386410b9202541f389d90266515450980f9001a30b2003c003006a001402281a50266001a01ac453053a059a00ec003001e09a4002876d0c0a0074a088ae2803b33247ab8c2c803318141ca400f80320014007803526020074042804f80a62e6a00ec00f00320014001816b029204cc00e4035801e00640028003068a04cc1f38637006a013c5ce8b991742166c5a8404f80060064002800f02660f9c31b8819138e3284044803502e633c412580550c8a013a02acca101120f7431b8003034a3eb414e95ab0ed6062431580c4806b05ac0bf8148801f006401a800f26022e6c002925900a70f9c40c8637138e04042f5400f806a006412580050006003c9aa925b138e27141f38cf1194231ec32286470112014c5cc8ba116a23db439d83bd2aa9014e1f386470c8a18dc027cd5500c500d600c8005000605ac0a4815903ee006c980801d278a1bdc610817f13c218dc04a401d87ce18dc0bf401b82921e1400e401980321dbc5cc8a290eee1f34010876d04960014001834502664fa485783e1087611345a8801b26a21c84004401980322e945ce803527d101361d280de806b28d40028adf0496000c7e380df16ae1824021815901fe02d45c9401980421db400c8005003a496a00cc819138e33c468889c518f6008400180ef00321db400e803516a62ca45d4843b1a6226f45c787ad23ea2a341ce8176806b000c0108819139a3034077876d04960014026804f17422b8c36d805300aa0dcc1ee8609006a2e5a02ac07300421db431b863d172e034c0bf85eb207e4552029c00515c601dc07692792039013e4e88881138a31ec06f8b27087634c4197917d171a291c0a88e90809b008440c89c518f6273460689c70eda00145ad8acf16a22c747b6877b0db600944fa815f0c8e01dc1b983dd0c122d3c01ad27900061b0414f808f099a14dc1668d9d09690096349844d0321007600180ef000a02cc021832902d605240b6819328ae133429b84b5049212c427985b100a605f46b78282803300843b6824b000a000c00c8ba5173a4fa400d8085146a037c5ab401b8166010c0b58149028a05b43318193088e452c0c084cd1d150066001800f81de06c40a3810500ee3eb41674005801e006c0028013823a044c068838b07c2043a002c013001e0014aa6817900150016001800f004a004c0028055003600645e383e7103218dc4e389c5194231ec5f8808907ba0074320803516f1007634c801d015218bc0dc86d30ac605340b08077025202340724019800a000c012801300aa006c0c2817907ba022480089df19ba4f5cac54005801e0064002800b822e02ba002c0030036003c012801300aa002c0d08019178e20644e28bf118f60014301803596962c845ba84bb16f9002e27d80058006006c007802500261db400e810b00aa00645e3800b06e620644e68cb700c217244e3895d1a1e2744440895705761aa40278775000a00d41fc82ad05fa2224464804d00d24cb40378ba91b422bfa037c819138a31ec0714035803600d45ad4005803620644e28c7b163a2cc41fc873b0009013e001800f004a004c02a86e7009e2eca030c2bb169628745bc8b2115de2dd41fc877500de3682005c01b178e0094354800f02161904322864706e220ac50e8b7916422bbc5e193d70eee0c344e882fd11022324005401980060094009876d00aa0064023817902c2046438684cf275a03748aa909c803b1a640dc801d0cba26fc0828161011a295408695d502420a4c2ff870d095e037200ec699015218bc05586d30d9e05342ae8587020a058403b801502520234147813505a1004e0388013003a003c5dc801b06860d1432080ea803b003c5dc80710026006ca50864100f613ec0308bc7014a0dcc15d93e9001e2ee400d8bc71032271c67880a7138a31ec97780e90e760fe400e407b801e06843b7911c80c3003c9f480710026003c1a18641068a000c173876d1772009400d92ef08764f5c1c6832f138e27141b98cf118f60f7415d80a70e7606ec3d68a8d00c2068400ed1970039018600c82e7024a035c096906301ba018403d40718006006c0078025016e2ee41a2807101d70f9c1c68385022101c60078025068a2ee400d81b90d32000c31b80a901561b4c36781cf0aba161c0828077002a0a3c1e990f525a207649eb89c518f601c45cd8d27175d01c6062807105c902de3b682e7019a0a5c06a86c08097) (q (ReplayFast.packedGroup 6 0x202004c0030012000400f800500d6010a004c007030e0074003818716ee000e003800100065534513800a800700240018015000d000e00380010e4a00140018153017a03b40c64009800e0004392800301ea478400b4007800e000402087290085001e003955f0001001e00480012aa242045dc800301de001c14f81890146575408284d3004d001e00087250006118c003810500ee05ec53e8fad07aa132422e81af025d001e26985bb000e17c2004c003000242045dc9551028a05ac0a485bb0e4a05b4003cf45011d00060028001024e017c00080d1000a049c087800702820e9400480190225001e000800700fa016c00180f5048a031c015813100a2055a004c001000e016c0028d5d1c420baa000c001000a496c00080070006001407a8ef4800300040048bae800300240098a95000e00040048819138a31ec1a494f3085e003409c8b91002600ac03a80c91ccd00360018005016603d40b380e7057a053400680fd01e2026408d80f3137e01dc29a80a8801b05c449f40098012008c000800d037200240e28007000a000c048802b008e289c06a8fb90fea0392006c0010012000c00381c501ea02440114009800220644e88881138a31ec006801106221a4c3488009004a0ba400d800f072e00a41f080390079002600680011032271463d801106221a44349868b13a222044e68e27138e3284003802105d20024007839700520f84067843b141a01ba014d4f7238a3d82004c819138a31ec18886910d261a2c4e68e27138e3284003906f163a2d3c5a98a1500fe002412580908043000c9078b93137a00ac3d6848c802300340008819138a31ec4e3895719422574003800500060ee423080f50022008432085c91f564744687802506a64d44083816f0c0a059402185e715963f4c1f08419089a01e2010c819138a31ec5bc8b75143a2c8480c935107c21064226802106d50046003800301ea00340008005012201646ab400d800220644e28bf118f600442ea800d004a1754002860525ca010c25d8aca804b00140564011801a00445bc8b75007a0f82008c007000a000c008829d004a04140c6914b01da430a012c78b0c510036001800701c20032010caef164200145698819138a2fc44e68c0d188e32f475b87230dc2128407b87188023000c0d2863707ce1db4003800501960274025915701710036003800501763322000c00100222064003800d0039006e00292e4801b17543e686e7000a000c006860525ca00fc011400d8f02515c0c38147001a00c40d2893d07961584082400180360044003800500062ddc0008021076e00a4012802b82a24a02014c075011a040a012c0050006001c00080328043001c002812a8003011c3a580010f2a1e8c076810c803700440028007030e1e0400183b7048a04c400d8c2d0e924d840588157020a056c03b401b8f0238840aa8d5701da00ac04692808023006c008801d8c0a004a008c011000d006e003801116ee0056009860b04b62d9a009c00515b90046002800300263324616801101b5004e3c080051c42053c6ab400d805e03540144007800e0014093805f000e003400a801280330e2c1f04015800e026c08786db001a044c00183a1003200540438cbd00ad0036003800d00b50066003801a801b001c0028127021e00640a083a51032271463d800d010e00140938141074a034404d80570716070c11986b90d0e505462c400d8036000c07791f501a20e2c2f58151037609dc3d68a8d0019006e00283fa8033001c00d8087021e000c02b8233000a0454230801d01a21f3404d8127037e0ee42ef89c7139a271420d8957196e303463d8c5906f200941b58369128623cc00c905d01f601243458c9d045a13b433d82ec803b0074001401582d60524336817e801f191c1fc8372800f001c00183b9001e00849808015173600b403382a32a8605cc4e389cd138a33c46508e2718f6344415b8e630532048c5d78349087e10f402e8baa805b00140454015805a00540078021000e008c5bb9175006900b600793010042001c0028ef5009d0056003800f004200540028cc9185a071c31b8ef50545008e0028c60802b003c9808021000e00140118263002a196c0e383308047003c9808021000e001477a802d002b00140298a84801f00140078395027a003c0038015000a0e5400186090c160d0409f815101a601d406a8297076e57541e98137269100560078003016600141ca86090c160d0409f815101a6036414b85b107b23b34959400f801e005401b8007000a098c01d837305460aecaa189c719e234444e28c7b139a303497283f90082010c0118c608087001471c4041800a268201dc06d253900de0018147006e033406a90ba806f00140078cc8802b001c00a8035800a3bd4aa14015800602cc003800f007608fc4308037006a00144e38ca1012a010406085bf0f82005404186d702ea4acc24580c28083003c0028c2c8077001466440378006011400286370c8200dc569886103063e32011c73b02b9003e0078003000e00ec0a88277048a008c31b85ef0bd60034172829f28ae027caea403b800600740078007000a098caa189c719e23444011863d0c8a2d3c5c78b8d15e601945cb4023800e0014131800305460dcc3b683dd2296575467b8108803b06c40a381051f5a0f640d28297017d) (ReplayFast.packedGroup 0 0xc00480010016001c00280430e5a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2434476 : (runProg 6 (evenMask 217) (s2434476,get4 s2434476 0) p2434476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h60 h64 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2434476 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2908,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3903,Z858,Z858⟩,Z1505,(R u60 (R u44 Z2235 44) 60)⟩,⟨⟨(R u7 Z295 7),Z3339,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z3976,Z1001,Z1001⟩,Z1624,Z2379⟩,⟨⟨Z501,Z3566,Z501,Z501⟩,⟨Z1168,(R Z4048 u91 91),Z1168,Z1168⟩,(R u44 Z1804 44),Z2580⟩,⟨⟨(R u70 Z674 70),Z3762,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,(R u7 Z1976 7),Z2780⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z3117 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z3921,Z894,Z894⟩,Z1526,Z2301⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3388,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3992,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),(R u107 Z2415 107)⟩,⟨⟨Z556,Z3608,Z556,Z556⟩,⟨Z1198,(R Z4066 u91 91),Z1198,Z1198⟩,Z1848,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3810,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,(R Z4152 u127 127),Z1392,Z1392⟩,Z2017,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z925,Z3940,Z925,Z925⟩,Z1545,Z2335⟩,⟨⟨Z391,Z3446,Z391,Z391⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1707,Z2465⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1234 57),(R Z4085 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1895,(R u60 Z2664 60)⟩,⟨⟨Z761,Z3841,Z761,Z761⟩,Z1450,Z2059,Z2835⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3310,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3956,Z978,Z978⟩,Z1587,Z2359⟩,⟨⟨Z453,Z3508,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4030,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z635 6),Z3725,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4105,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1940 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z800 1),Z3877,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1483,(R u44 Z2128 44),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2923 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3907,Z868,Z868⟩,Z1511,(R u60 (R u44 Z2242 44) 60)⟩,⟨⟨(R u71 Z301 71),Z3353,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3980,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1629,Z2384⟩,⟨⟨(R Z521 u91 91),Z3574,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1176,Z4052,Z1176,Z1176⟩,Z1812,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z682,Z3773,Z682,Z682⟩,⟨(R u60 Z1379 60),Z4138,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u71 Z1991 71),Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3158,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3925,Z898,Z898⟩,Z1531,Z2311⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3410,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1658 1),Z2435⟩,⟨⟨Z565,Z3614,Z565,Z565⟩,⟨Z1207,(R (R Z4071 u91 91) u115 115),Z1207,Z1207⟩,Z1852,(R u60 Z2649 60)⟩,⟨⟨(R u71 Z723 71),Z3820,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1412,(R (R Z4157 u115 115) u127 127),Z1412,Z1412⟩,Z2028,Z2804⟩⟩,⟨⟨⟨Z161,(R Z3210 u122 122),Z161,Z161⟩,⟨(R (R Z950 u91 91) u115 115),Z3944,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1550,Z2341⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3472,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),Z4016,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2475⟩,⟨⟨Z612,Z3661,Z612,Z612⟩,⟨Z1271,Z4090,Z1271,Z1271⟩,Z1905,Z2685⟩,⟨⟨Z772,Z3860,Z772,Z772⟩,Z1454,(R u57 Z2070 57),(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3315 u124 124) u127 127),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z3962,Z988,Z988⟩,(R Z1610 u64 64),Z2363⟩,⟨⟨Z460,Z3517,Z460,Z460⟩,⟨(R u71 Z1139 71),Z4034,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,Z2542⟩,⟨⟨(R u6 Z644 6),Z3735,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4109,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z808 1),Z3881,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,Z2161,Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2927 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3911,Z876,Z876⟩,Z1516,Z2277⟩,⟨⟨(R u71 Z309 71),Z3375,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3984,Z1034,Z1034⟩,Z1634,Z2396⟩,⟨⟨(R u44 Z534 44),Z3589,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1186,(R Z4057 u115 115),Z1186,Z1186⟩,Z1829,Z2595⟩,⟨⟨(R u7 Z694 7),Z3778,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u60 Z1384 60),(R Z4142 u53 53),(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u71 Z1999 71),Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3181 u58 58) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,(R Z3929 u53 53),Z905,Z905⟩,Z1535,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3417,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4002,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),(R u44 Z2440 44)⟩,⟨⟨(R Z577 u108 108),Z3620,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1215,(R (R Z4076 u91 91) u127 127),Z1215,Z1215⟩,Z1880,Z2654⟩,⟨⟨(R u71 Z730 71),Z3826,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1423 u91 91) u124 124),Z4163,(R (R Z1423 u91 91) u124 124),(R (R Z1423 u91 91) u124 124)⟩,Z2039,Z2812⟩⟩,⟨⟨⟨Z188,(R (R Z3232 u59 59) u64 64),Z188,Z188⟩,⟨Z956,Z3948,Z956,Z956⟩,Z1558,Z2346⟩,⟨⟨Z433,Z3489,Z433,Z433⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,Z1727,(R Z2483 u108 108)⟩,⟨⟨Z619,Z3690,Z619,Z619⟩,⟨Z1283,Z4095,Z1283,Z1283⟩,(R u6 Z1918 6),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z781,Z3864,Z781,Z781⟩,Z1468,(R u57 Z2083 57),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z3966,Z992,Z992⟩,Z1616,Z2368⟩,⟨⟨Z469,Z3524,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4039,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1773,Z2554⟩,⟨⟨(R u6 Z651 6),Z3743,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1334,Z4115,Z1334,Z1334⟩,Z1952,Z2765⟩,⟨⟨(R u65 Z824 65),Z3885,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,Z3915,Z884,Z884⟩,Z1520,Z2289⟩,⟨⟨(R u71 Z313 71),Z3382,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,Z1638,(R u107 Z2409 107)⟩,⟨⟨(R u44 Z540 44),Z3598,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1191,(R Z4062 u127 127),Z1191,Z1191⟩,Z1837,Z2610⟩,⟨⟨(R u7 Z701 7),Z3786,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u60 Z1388 60),(R Z4147 u115 115),(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u71 Z2004 71),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,Z3935,Z916,Z916⟩,Z1540,Z2330⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),(R Z4006 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1696,Z2450⟩,⟨⟨Z590,Z3635,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4081,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1886,(R u60 Z2658 60)⟩,⟨⟨Z749,Z3830,Z749,Z749⟩,Z1428,Z2048,Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3237 u59 59),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3952,Z973,Z973⟩,(R (R Z1583 u91 91) u127 127),Z2355⟩,⟨⟨Z443,Z3500,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4025,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1736,(R Z2487 u108 108)⟩,⟨⟨(R Z628 u69 69),Z3703,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),Z4100,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1924 6),Z2729⟩,⟨⟨Z789,Z3873,Z789,Z789⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2121 44),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z997,(R Z3970 u53 53),Z997,Z997⟩,Z1620,Z2374⟩,⟨⟨Z480,Z3550,Z480,Z480⟩,⟨(R u71 Z1155 71),(R Z4043 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1795 u115 115),(R Z2565 u58 58)⟩,⟨⟨(R u70 Z667 70),Z3752,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1345 u59 59),Z4119,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1968 7),Z2770⟩,⟨⟨Z847,Z3898,Z847,Z847⟩,Z1497,(R u107 Z2214 107),Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2909,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3904,Z860,Z860⟩,Z1508,(R u60 (R u44 Z2237 44) 60)⟩,⟨⟨(R u7 Z296 7),Z3341,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,(R Z3977 u127 127),Z1002,Z1002⟩,Z1626,Z2380⟩,⟨⟨(R u107 Z504 107),Z3568,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1170,Z4049,Z1170,Z1170⟩,Z1806,Z2583⟩,⟨⟨(R u70 Z676 70),Z3763,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1376,(R Z4134 u115 115),Z1376,Z1376⟩,(R u7 Z1977 7),Z2781⟩⟩,⟨⟨⟨Z35,(R u57 Z3118 57),Z35,Z35⟩,⟨Z895,Z3922,Z895,Z895⟩,Z1528,Z2302⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3390,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3993,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),(R u107 Z2419 107)⟩,⟨⟨Z558,Z3610,Z558,Z558⟩,⟨Z1200,(R Z4068 u91 91),Z1200,Z1200⟩,(R Z1849 u108 108),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3811,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 Z1393 60),(R (R Z4153 u53 53) u115 115),(R u60 Z1393 60),(R u60 Z1393 60)⟩,Z2019,Z2801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z947 u115 115),Z3941,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1546,Z2336⟩,⟨⟨(R u65 Z396 65),Z3469,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),(R Z4013 u127 127),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1710,Z2469⟩,⟨⟨(R Z604 u5 5),Z3645,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1235 57),Z4086,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1900 u69 69),(R u60 Z2665 60)⟩,⟨⟨Z768,Z3854,Z768,Z768⟩,Z1451,Z2060,Z2836⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3311 u124 124) u127 127),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z981,Z3957,Z981,Z981⟩,Z1589,Z2360⟩,⟨⟨Z454,Z3510,Z454,Z454⟩,⟨(R u7 Z1127 7),(R Z4031 u127 127),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1745,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z638 6),Z3727,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4106,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1941 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3878,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1484,(R u44 Z2130 44),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2924 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3908,Z872,Z872⟩,Z1512,(R u60 (R u44 Z2243 44) 60)⟩,⟨⟨(R u71 Z302 71),Z3357,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3981,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1630,Z2385⟩,⟨⟨Z527,Z3575,Z527,Z527⟩,⟨Z1178,Z4054,Z1178,Z1178⟩,(R u44 Z1819 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z686,Z3774,Z686,Z686⟩,⟨Z1380,(R Z4139 u127 127),Z1380,Z1380⟩,(R u71 Z1993 71),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3178,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z3926,Z900,Z900⟩,Z1532,Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3412,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3999,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),(R u44 Z2436 44)⟩,⟨⟨Z574,Z3615,Z574,Z574⟩,⟨Z1210,(R (R Z4072 u53 53) u91 91),Z1210,Z1210⟩,Z1863,Z2651⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1413,(R Z4158 u53 53),Z1413,Z1413⟩,Z2033,Z2805⟩⟩,⟨⟨⟨Z162,Z3225,Z162,Z162⟩,⟨Z951,Z3945,Z951,Z951⟩,Z1552,Z2342⟩,⟨⟨Z421,Z3473,Z421,Z421⟩,⟨(R u70 Z1100 70),(R Z4017 u91 91),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2476⟩,⟨⟨Z613,Z3663,Z613,Z613⟩,⟨Z1274,Z4091,Z1274,Z1274⟩,(R u6 Z1912 6),Z2686⟩,⟨⟨Z775,Z3861,Z775,Z775⟩,Z1456,(R u57 Z2072 57),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3317,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z3963,Z989,Z989⟩,(R Z1612 u64 64),Z2365⟩,⟨⟨Z463,Z3519,Z463,Z463⟩,⟨(R u71 Z1142 71),Z4035,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1758,Z2545⟩,⟨⟨(R u6 Z647 6),Z3737,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1324,Z4111,Z1324,Z1324⟩,(R u70 Z1949 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3882,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2928 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3912,Z878,Z878⟩,Z1517,Z2278⟩,⟨⟨(R u71 Z310 71),Z3376,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,(R Z3985 u91 91),Z1035,Z1035⟩,Z1635,Z2398⟩,⟨⟨(R u44 Z536 44),Z3591,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1187,(R Z4058 u53 53),Z1187,Z1187⟩,Z1831,Z2598⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u60 Z1385 60),Z4143,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u71 Z2000 71),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3183 u58 58),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,(R Z3930 u53 53),Z907,Z907⟩,Z1537,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z373 1),Z3418,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),(R Z4003 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),(R u44 Z2442 44)⟩,⟨⟨(R Z578 u108 108),Z3623,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1220 57),Z4077,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1881,(R u60 Z2655 60)⟩,⟨⟨(R u71 Z732 71),Z3827,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1424 u91 91) u124 124),(R Z4164 u127 127),(R (R Z1424 u91 91) u124 124),(R (R Z1424 u91 91) u124 124)⟩,Z2042,Z2813⟩⟩,⟨⟨⟨Z189,(R (R Z3233 u59 59) u64 64),Z189,Z189⟩,⟨Z958,(R Z3949 u91 91),Z958,Z958⟩,Z1562,Z2348⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,Z1730,(R Z2484 u108 108)⟩,⟨⟨Z622,Z3691,Z622,Z622⟩,⟨Z1286,(R Z4096 u115 115),Z1286,Z1286⟩,(R u6 Z1920 6),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z784,Z3866,Z784,Z784⟩,(R (R Z1476 u89 89) u125 125),(R Z2086 u43 43),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,(R Z3967 u115 115),Z993,Z993⟩,Z1617,Z2369⟩,⟨⟨Z472,Z3545,Z472,Z472⟩,⟨(R u71 Z1150 71),Z4040,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u107 Z1774 107),Z2560⟩,⟨⟨(R u6 Z653 6),Z3746,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1336,Z4116,Z1336,Z1336⟩,Z1958,Z2766⟩,⟨⟨(R u65 Z830 65),Z3886,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R (R Z2168 u105 105) u122 122),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3106 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z886,Z3916,Z886,Z886⟩,Z1522,Z2297⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3384,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3989,Z1043,Z1043⟩,Z1639,Z2410⟩,⟨⟨(R u44 Z543 44),Z3599,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1193,(R Z4063 u91 91),Z1193,Z1193⟩,Z1841,Z2613⟩,⟨⟨(R u7 Z703 7),Z3787,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1389,(R Z4148 u53 53),Z1389,Z1389⟩,Z2005,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3200,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,Z3936,Z919,Z919⟩,Z1541,Z2331⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),Z4007,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1699,(R Z2459 u64 64)⟩,⟨⟨Z596,Z3639,Z596,Z596⟩,⟨(R u57 Z1229 57),Z4082,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1889,Z2660⟩,⟨⟨Z755,Z3833,Z755,Z755⟩,Z1431,Z2049,Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3304,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3953,Z975,Z975⟩,(R Z1584 u127 127),Z2356⟩,⟨⟨Z448,Z3501,Z448,Z448⟩,⟨(R u7 Z1120 7),(R Z4026 u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1741,(R u57 Z2490 57)⟩,⟨⟨(R Z630 u69 69),Z3707,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1294 u58 58),(R Z4101 u127 127),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1925 6),Z2730⟩,⟨⟨Z792,Z3874,Z792,Z792⟩,(R (R Z1480 u89 89) u125 125),Z2122,Z2886⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3331,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3971,Z998,Z998⟩,Z1621,Z2376⟩,⟨⟨Z486,Z3553,Z486,Z486⟩,⟨(R u71 Z1156 71),Z4044,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z668 70),Z3754,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1346 u59 59),Z4121,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1971 7),Z2771⟩,⟨⟨Z849,Z3900,Z849,Z849⟩,Z1499,(R u123 (R u107 Z2215 107) 123),Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2910,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3905,Z863,Z863⟩,Z1509,(R u60 (R u44 Z2239 44) 60)⟩,⟨⟨(R u7 Z297 7),Z3351,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,(R Z3978 u127 127),Z1003,Z1003⟩,Z1627,Z2381⟩,⟨⟨(R u107 Z507 107),Z3570,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1172,Z4050,Z1172,Z1172⟩,(R u44 Z1808 44),Z2586⟩,⟨⟨(R u70 Z677 70),Z3767,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,(R Z4135 u53 53),Z1377,Z1377⟩,(R u7 Z1978 7),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3124 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z896,Z3923,Z896,Z896⟩,Z1529,Z2304⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3403,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z3994,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),(R u107 Z2421 107)⟩,⟨⟨Z559,Z3611,Z559,Z559⟩,⟨Z1202,(R Z4069 u91 91),Z1202,Z1202⟩,(R Z1850 u108 108),Z2647⟩,⟨⟨(R u71 Z720 71),Z3816,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u60 Z1394 60),(R Z4154 u115 115),(R u60 Z1394 60),(R u60 Z1394 60)⟩,Z2023,Z2802⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3208 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z948 u91 91) u115 115),Z3942,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1547,Z2337⟩,⟨⟨(R u65 Z399 65),Z3470,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),(R Z4014 u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2470⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,⟨Z1237,Z4088,Z1237,Z1237⟩,(R Z1901 u69 69),Z2666⟩,⟨⟨Z769,Z3858,Z769,Z769⟩,Z1452,Z2061,(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3312 u124 124) u127 127),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z985,Z3958,Z985,Z985⟩,Z1601,Z2361⟩,⟨⟨Z457,Z3512,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1746,(R Z2511 u53 53)⟩,⟨⟨(R u6 Z641 6),Z3729,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4107 u115 115),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1944 70),(R Z2749 u113 113)⟩,⟨⟨(R u1 Z804 1),Z3879,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,Z2135,Z2891⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2925 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,(R Z3909 u91 91),Z873,Z873⟩,Z1513,(R u44 (R Z2245 u43 43) 44)⟩,⟨⟨(R u71 Z303 71),Z3372,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1031,Z3982,Z1031,Z1031⟩,Z1631,Z2390⟩,⟨⟨Z528,Z3577,Z528,Z528⟩,⟨Z1181,Z4055,Z1181,Z1181⟩,Z1822,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3775,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u60 Z1382 60),Z4140,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u71 Z1994 71),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3179 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,(R Z3927 u115 115),Z902,Z902⟩,Z1533,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3413,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4000,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1661,Z2437⟩,⟨⟨(R Z575 u108 108),Z3616,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1212,(R Z4073 u91 91),Z1212,Z1212⟩,(R (R Z1875 u5 5) u53 53),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1415,(R Z4160 u53 53),Z1415,Z1415⟩,Z2034,Z2806⟩⟩,⟨⟨⟨Z163,Z3227,Z163,Z163⟩,⟨Z952,Z3946,Z952,Z952⟩,Z1553,Z2343⟩,⟨⟨Z424,Z3477,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2477⟩,⟨⟨Z616,Z3670,Z616,Z616⟩,⟨Z1275,Z4093,Z1275,Z1275⟩,(R u6 Z1914 6),Z2689⟩,⟨⟨Z777,Z3862,Z777,Z777⟩,Z1457,(R u57 Z2074 57),Z2859⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3318,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z3964,Z990,Z990⟩,(R Z1613 u64 64),Z2366⟩,⟨⟨Z466,Z3521,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4036,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1768 u43 43),Z2548⟩,⟨⟨(R u6 Z648 6),Z3739,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1327,(R Z4112 u127 127),Z1327,Z1327⟩,(R u70 Z1950 70),Z2753⟩,⟨⟨Z814,Z3883,Z814,Z814⟩,Z1490,(R (R Z2165 u105 105) u108 108),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3913,Z880,Z880⟩,Z1518,Z2280⟩,⟨⟨(R u71 Z311 71),Z3378,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,(R Z3986 u91 91),Z1037,Z1037⟩,Z1636,(R Z2404 u43 43)⟩,⟨⟨(R u44 Z537 44),Z3593,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1189,Z4059,Z1189,Z1189⟩,Z1832,Z2601⟩,⟨⟨(R u7 Z697 7),Z3783,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,Z4145,Z1386,Z1386⟩,(R u71 Z2002 71),Z2791⟩⟩,⟨⟨⟨Z88,(R (R Z3184 u58 58) u64 64),Z88,Z88⟩,⟨Z911,Z3931,Z911,Z911⟩,Z1538,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),Z3424,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),(R Z4004 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1687 u105 105) u113 113),Z2444⟩,⟨⟨(R Z579 u108 108),Z3632,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1223 57),Z4078,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1883,(R u60 Z2656 60)⟩,⟨⟨Z735,Z3828,Z735,Z735⟩,⟨(R (R Z1425 u91 91) u124 124),(R Z4167 u127 127),(R (R Z1425 u91 91) u124 124),(R (R Z1425 u91 91) u124 124)⟩,Z2043,Z2814⟩⟩,⟨⟨⟨Z190,(R (R Z3234 u59 59) u64 64),Z190,Z190⟩,⟨Z964,(R Z3950 u91 91),Z964,Z964⟩,Z1563,Z2351⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,⟨(R u7 Z1113 7),Z4023,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1731,Z2485⟩,⟨⟨Z625,Z3696,Z625,Z625⟩,⟨(R Z1291 u58 58),(R Z4097 u53 53),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1921 6),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z786,Z3868,Z786,Z786⟩,(R (R Z1477 u89 89) u125 125),Z2117,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,(R Z3968 u115 115),Z995,Z995⟩,Z1618,Z2371⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4041,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u107 Z1777 107),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z661 70),Z3749,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1339,(R Z4117 u115 115),Z1339,Z1339⟩,(R u7 Z1965 7),Z2767⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3896,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,(R (R Z2169 u108 108) u122 122),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3111 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z3917,Z889,Z889⟩,Z1523,Z2299⟩,⟨⟨Z315,Z3385,Z315,Z315⟩,⟨Z1045,Z3990,Z1045,Z1045⟩,Z1640,Z2412⟩,⟨⟨Z554,Z3602,Z554,Z554⟩,⟨Z1194,(R Z4064 u91 91),Z1194,Z1194⟩,(R Z1846 u108 108),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3789,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u60 Z1390 60),Z4149,(R u60 Z1390 60),(R u60 Z1390 60)⟩,Z2011,Z2796⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3204,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z921,(R Z3937 u127 127),Z921,Z921⟩,Z1543,Z2332⟩,⟨⟨(R u1 Z385 1),Z3443,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1086 70),Z4008,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,Z2463⟩,⟨⟨Z599,Z3641,Z599,Z599⟩,⟨(R u57 Z1231 57),Z4083,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1890,(R u60 Z2661 60)⟩,⟨⟨Z758,Z3835,Z758,Z758⟩,Z1432,Z2051,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3305,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z976,Z3954,Z976,Z976⟩,(R (R Z1585 u91 91) u127 127),Z2357⟩,⟨⟨Z450,Z3505,Z450,Z450⟩,⟨(R u7 Z1122 7),(R Z4027 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1742,(R u57 Z2496 57)⟩,⟨⟨(R Z631 u69 69),Z3708,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1295 u58 58),Z4102,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1935 70),Z2736⟩,⟨⟨(R u1 Z795 1),Z3875,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1481,Z2124,Z2887⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3333,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3972,Z999,Z999⟩,Z1622,Z2377⟩,⟨⟨(R Z496 u43 43),Z3563,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1158,Z4046,Z1158,Z1158⟩,Z1800,(R Z2567 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1347 u59 59),(R Z4122 u127 127),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1973 7),(R Z2776 u53 53)⟩,⟨⟨Z854,Z3901,Z854,Z854⟩,Z1500,(R u123 (R u107 Z2216 107) 123),Z2906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2911,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3906,Z866,Z866⟩,Z1510,(R u60 (R u44 Z2240 44) 60)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3352,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,Z1628,Z2382⟩,⟨⟨(R u107 Z513 107),Z3572,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1174,Z4051,Z1174,Z1174⟩,(R u44 Z1810 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u70 Z679 70),Z3771,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,Z4136,Z1378,Z1378⟩,(R u71 Z1988 71),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3129 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z897,Z3924,Z897,Z897⟩,Z1530,Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3408,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,(R u1 Z1655 1),(R Z2432 u127 127)⟩,⟨⟨Z564,Z3613,Z564,Z564⟩,⟨Z1204,(R Z4070 u91 91),Z1204,Z1204⟩,(R Z1851 u108 108),Z2648⟩,⟨⟨(R u71 Z721 71),Z3817,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u60 Z1395 60),(R Z4156 u115 115),(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z2025,Z2803⟩⟩,⟨⟨⟨Z141,(R (R Z3209 u122 122) u125 125),Z141,Z141⟩,⟨(R (R Z949 u91 91) u115 115),Z3943,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1549,Z2339⟩,⟨⟨(R u65 Z405 65),Z3471,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2471⟩,⟨⟨Z610,Z3656,Z610,Z610⟩,⟨Z1269,(R Z4089 u127 127),Z1269,Z1269⟩,(R Z1902 u69 69),(R u60 Z2667 60)⟩,⟨⟨Z771,Z3859,Z771,Z771⟩,Z1453,Z2063,(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3313 u124 124) u127 127),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3961,Z986,Z986⟩,(R Z1609 u64 64),Z2362⟩,⟨⟨Z459,Z3515,Z459,Z459⟩,⟨(R u7 Z1130 7),(R Z4033 u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,Z2541⟩,⟨⟨(R u6 Z642 6),Z3733,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4108 u53 53),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1946 70),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z806 1),Z3880,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R Z2142 u58 58),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2926 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z3910 u91 91),Z875,Z875⟩,Z1514,Z2276⟩,⟨⟨(R u71 Z308 71),Z3373,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3983,Z1032,Z1032⟩,Z1633,Z2392⟩,⟨⟨(R u44 Z531 44),Z3579,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1184,Z4056,Z1184,Z1184⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3776,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,(R Z4141 u115 115),Z1383,Z1383⟩,(R u71 Z1997 71),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3180 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,(R Z3928 u115 115),Z903,Z903⟩,Z1534,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z368,Z3415,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4001,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),Z2439⟩,⟨⟨(R Z576 u108 108),Z3619,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1213,(R Z4075 u91 91),Z1213,Z1213⟩,Z1879,Z2653⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,(R (R Z4161 u53 53) u127 127),Z1418,Z1418⟩,Z2038,Z2811⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨Z955,Z3947,Z955,Z955⟩,Z1555,Z2345⟩,⟨⟨Z431,Z3488,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4019,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,(R Z2482 u108 108)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨Z1277,Z4094,Z1277,Z1277⟩,(R u6 Z1915 6),Z2692⟩,⟨⟨Z778,Z3863,Z778,Z778⟩,Z1462,(R u57 Z2081 57),Z2863⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3319,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,Z3965,Z991,Z991⟩,Z1614,Z2367⟩,⟨⟨Z468,Z3522,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4037,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1771 u43 43),Z2551⟩,⟨⟨(R u6 Z650 6),Z3742,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1333,Z4114,Z1333,Z1333⟩,(R u70 Z1951 70),Z2764⟩,⟨⟨(R u65 Z821 65),Z3884,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 (R u44 Z3072 44) 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,Z3914,Z882,Z882⟩,Z1519,Z2283⟩,⟨⟨(R u71 Z312 71),Z3380,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3987,Z1039,Z1039⟩,Z1637,(R Z2407 u43 43)⟩,⟨⟨Z538,Z3596,Z538,Z538⟩,⟨Z1190,Z4061,Z1190,Z1190⟩,Z1835,Z2607⟩,⟨⟨(R u7 Z700 7),Z3784,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1387,(R Z4146 u127 127),Z1387,Z1387⟩,(R u71 Z2003 71),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3198,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z913,Z3932,Z913,Z913⟩,Z1539,Z2329⟩,⟨⟨(R u1 Z377 1),Z3425,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),(R Z4005 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,(R u44 Z2448 44)⟩,⟨⟨Z580,Z3633,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4079,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1884,Z2657⟩,⟨⟨Z739,Z3829,Z739,Z739⟩,(R (R Z1426 u91 91) u124 124),Z2045,Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3236 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3951,Z972,Z972⟩,(R (R Z1582 u91 91) u127 127),Z2354⟩,⟨⟨Z442,Z3498,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4024,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1733,(R Z2486 u108 108)⟩,⟨⟨(R Z627 u69 69),Z3701,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),Z4098,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1923 6),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z787,Z3872,Z787,Z787⟩,(R Z1478 u125 125),(R u44 Z2119 44),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3324,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z996,(R Z3969 u53 53),Z996,Z996⟩,Z1619,Z2372⟩,⟨⟨Z477,Z3547,Z477,Z477⟩,⟨(R u71 Z1153 71),(R Z4042 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u107 Z1783 107),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z664 70),Z3750,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1344 u59 59),(R Z4118 u53 53),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1967 7),Z2768⟩,⟨⟨Z845,Z3897,Z845,Z845⟩,Z1496,(R u123 (R u107 Z2213 107) 123),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3112 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z892,Z3918,Z892,Z892⟩,Z1525,Z2300⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3386,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3991,Z1048,Z1048⟩,(R u1 Z1644 1),(R u107 Z2413 107)⟩,⟨⟨Z555,Z3603,Z555,Z555⟩,⟨Z1196,(R Z4065 u91 91),Z1196,Z1196⟩,(R Z1847 u108 108),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3792,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 Z1391 60),Z4151,(R u60 Z1391 60),(R u60 Z1391 60)⟩,Z2013,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z924,(R Z3938 u127 127),Z924,Z924⟩,Z1544,Z2334⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1705,Z2464⟩,⟨⟨(R Z601 u5 5),Z3642,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1232 57),(R Z4084 u115 115),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1892,(R u60 Z2662 60)⟩,⟨⟨Z760,Z3837,Z760,Z760⟩,Z1449,Z2054,(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3306,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3955,Z977,Z977⟩,(R (R Z1586 u91 91) u127 127),Z2358⟩,⟨⟨Z451,Z3506,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4028,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1743,(R u57 Z2497 57)⟩,⟨⟨Z633,Z3710,Z633,Z633⟩,⟨Z1312,Z4104,Z1312,Z1312⟩,(R u70 Z1938 70),Z2742⟩,⟨⟨(R u1 Z798 1),Z3876,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1482,Z2126,Z2888⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3335,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1000,Z3975,Z1000,Z1000⟩,Z1623,Z2378⟩,⟨⟨(R Z499 u43 43),Z3564,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨Z1163,(R Z4047 u127 127),Z1163,Z1163⟩,Z1803,Z2579⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1348 u59 59),Z4132,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1974 7),(R Z2777 u53 53)⟩,⟨⟨Z856,Z3902,Z856,Z856⟩,Z1502,(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2434476 ok2434476)
