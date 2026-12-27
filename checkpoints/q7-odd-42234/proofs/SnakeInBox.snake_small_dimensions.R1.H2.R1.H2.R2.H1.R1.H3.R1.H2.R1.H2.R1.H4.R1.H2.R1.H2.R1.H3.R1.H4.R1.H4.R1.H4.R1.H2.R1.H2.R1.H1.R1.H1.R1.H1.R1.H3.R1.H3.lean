import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2437641 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (lf 11215908654132681343016) (lf 15705161931) (lf 139104127639725)) (node (lf 101715094446217) (lf 3825541145) (lf 1008921229322191048) (lf 141303419363561)) (node (lf 10625612834976808796184) (lf 139100905971869) (lf 436900846807679008) (lf 3227907)) (node (lf 8560118009301034123400) (lf 141300197728417) (lf 7047258153) (lf 3342667))) (node (node (node (lf 13691617436) (lf 128655746220096) (lf 13691617436) (lf 13691617436)) (lf 3959873587) (lf 14832771277) (lf 62129856929839)) (node (lf 12483543195) (lf 34638710399027) (lf 15101272217) (lf 811059)) (node (lf 1368229) (lf 69823350956063) (lf 6778806339) (lf 3244303)) (node (lf 3288703019) (lf 55530505183301) (lf 1080992019110461608) (lf 98966247473176))) (node (node (node (lf 1243008891927830546) (lf 2080894) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 1499191) (lf 14027448519) (lf 140203907735787)) (node (lf 14832378013) (lf 35738222026797) (lf 68725987057741) (lf 69826438225983)) (node (lf 125906229469349) (lf 106115691372703) (lf 127558718357668) (lf 3178789)) (node (lf 15906250925) (lf 15503794375) (lf 486447590205374506) (lf 105564391079976))) (node (node (node (lf 100066162573463) (lf 131957099724906) (lf 100066162573463) (lf 100066162573463)) (lf 31339772813337) (lf 62127843418185) (lf 9372026984762366017710)) (node (lf 10805829783) (lf 95509714830349899919622172) (lf 8523603999) (lf 141304358904033)) (node (lf 12282355879) (lf 35738356260897) (lf 127558852591782) (lf 3277117)) (node (lf 11879702695) (lf 128106595147913) (lf 68727060930661) (lf 125356405981236)))) (node (node (node (node (lf 145140366901257) (lf 123157785346106) (lf 145140366901257) (lf 145140366901257)) (lf 106114751783081) (lf 7315497035) (lf 139104396091597)) (node (lf 7969822190145161576596) (lf 106115288719529) (lf 1777815) (lf 141303419363505)) (node (lf 106113677910169) (lf 9298023808194401632412) (lf 123710025113761) (lf 3350935)) (node (lf 58827831894059) (lf 9445602264933595545776) (lf 7047028777) (lf 3195229))) (node (node (node (lf 148439304618014) (lf 1638472) (lf 148439304618014) (lf 148439304618014)) (lf 1482805) (lf 15906611405) (lf 69826572574799)) (node (lf 2214830101) (lf 32439015923739) (lf 6376104011) (lf 8389492828)) (node (lf 1351717) (lf 69823216705583) (lf 1876069) (lf 3178773)) (node (lf 3288703013) (lf 13691846853) (lf 1925227) (lf 109961363914776))) (node (node (node (lf 12080840853) (lf 131956428636256) (lf 12080840853) (lf 12080840853)) (lf 279253966913945622) (lf 14966972619) (lf 132507192058063)) (node (lf 8117414157133615939732) (lf 33539064504349) (lf 139103322218653) (lf 69826371108926)) (node (lf 56628003282983) (lf 105015911309487) (lf 61029942616103) (lf 3211559)) (node (lf 1433647) (lf 44535120453701) (lf 129758144315562) (lf 125355600674856))) (node (node (node (lf 18143619768329) (lf 139654083887216) (lf 18143619768329) (lf 18143619768329)) (lf 4362543159) (lf 12396716465226540220488) (lf 1974385)) (node (lf 14966579355) (lf 139101174472891) (lf 140202833862863) (lf 141304224686273)) (node (lf 1035927981531660455) (lf 292768064666533920) (lf 62129454243941) (lf 3309887)) (node (lf 16040452267) (lf 8560262142083443769540) (lf 68727060930605) (lf 138550545711156)))) (node (node (node (node (lf 13423018121) (lf 131953878499386) (lf 13423018121) (lf 13423018121)) (lf 132504104607917) (lf 6241755205) (lf 8855504637150434525356)) (node (lf 1269787) (lf 106115288703129) (lf 14966907031) (lf 141303419347121)) (node (lf 123705863938201) (lf 35738356244535) (lf 9445746397716005191888) (lf 3178765)) (node (lf 12550774955) (lf 9445602263833815416992) (lf 132506789404873) (lf 3211631))) (node (node (node (lf 13825851550) (lf 128656283091016) (lf 13825851550) (lf 13825851550)) (lf 252230719546621972) (lf 6376005711) (lf 61030076833839)) (node (lf 6241361941) (lf 279255615845777434) (lf 6174621722) (lf 141304224653501)) (node (lf 55528894341157) (lf 96111964126363120197550110) (lf 486445941139456068) (lf 3211543)) (node (lf 7315234853) (lf 1630279) (lf 59930565173323) (lf 126454038577176))) (node (node (node (lf 30238650343447) (lf 128658162139236) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 16040845519) (lf 140203773485287)) (node (lf 6375612447) (lf 35738221977645) (lf 138553297830044) (lf 140754603065566)) (node (lf 1324114368627277863) (lf 140200551866527) (lf 495453140528414790) (lf 3195179)) (node (lf 7449485359) (lf 3837283095438648967176) (lf 68727060930667) (lf 138549740404776))) (node (node (lf 3246879176145877778440) (lf 35737953542169) (lf 132505178595533) (lf 62129722499121)) (node (lf 1318945) (lf 139100906021037) (lf 1144037465621381278) (lf 1157564759124345024)) (node (lf 3837174991453258285064) (lf 106115691421873) (lf 7584161895) (lf 3227973)) (node (lf 8781505959783715651750) (lf 8560262142083443753096) (lf 132507057873125) (lf 109963377180726)))) (node (node (node (node (lf 147339658756124) (lf 1572928) (lf 147339658756124) (lf 147339658756124)) (lf 1080969475564880044) (lf 13758980293) (lf 1957999)) (node (lf 10404224882845128286226) (lf 833265998702641304) (lf 53332287234073) (lf 8892402629997261095088)) (node (lf 1008894837821505688) (lf 35738356211759) (lf 9445746397715736690848) (lf 3293453)) (node (lf 15772016811) (lf 5033746499) (lf 132506789388457) (lf 3252619))) (node (node (node (lf 1812127763) (lf 1884262) (lf 1812127763) (lf 1812127763)) (lf 103366442524820) (lf 6375989319) (lf 69826438291503)) (node (lf 12684861595) (lf 103366643761306) (lf 8389402717) (lf 1153060608667254972)) (node (lf 15369314469) (lf 106115691405487) (lf 128108474179749) (lf 3195163)) (node (lf 12684992683) (lf 1468216364308684866) (lf 58830516477995) (lf 139648178307096))) (node (node (node (lf 100615985504407) (lf 128658296356966) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 53331750412361) (lf 140203773485231)) (node (lf 4228112407) (lf 68723839311901) (lf 6510338079) (lf 140203706269886)) (node (lf 15503532199) (lf 9371810785588751483038) (lf 131407277777063) (lf 3244337)) (node (lf 4228243495) (lf 114912455614661) (lf 59930565189709) (lf 105565196386356))) (node (node (lf 101715094462613) (lf 3825639449) (lf 123709085556937) (lf 508967238012370992)) (node (lf 35736342732825) (lf 139101174472885) (lf 53332689952801) (lf 3162371)) (node (lf 6789194545579406164104) (lf 106115557171377) (lf 7584161893) (lf 3227975)) (node (lf 35737416605737) (lf 7181262915) (lf 139104127639781) (lf 126456051843126))))) (node (node (node (node (node (lf 17314627602) (lf 105565599039546) (lf 17314627602) (lf 17314627602)) (lf 11216124826914795126824) (lf 1679437) (lf 139104396091621)) (node (lf 119309428007061) (lf 106115288719541) (lf 1080978823360118984) (lf 132507192074449)) (node (lf 10625756950164884652056) (lf 7084401006900703232156) (lf 436899747296051232) (lf 3260675)) (node (lf 8560118009301034107016) (lf 141300197695665) (lf 7584161865) (lf 3178833))) (node (node (node (lf 385055) (lf 131954281152576) (lf 385055) (lf 385055)) (lf 3691405331) (lf 15906513101) (lf 69826572574823)) (node (lf 1286173) (lf 34638710399019) (lf 14564270233) (lf 802866)) (node (lf 1400997) (lf 34638576148527) (lf 7181492323) (lf 3260687)) (node (lf 3020251173) (lf 1459208065542299714) (lf 1049465172316979368) (lf 100065759117336))) (node (node (node (lf 1243022086335799314) (lf 125359358771296) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 34638307680295) (lf 14966989007) (lf 132507192090831)) (node (lf 12684861589) (lf 35738222026781) (lf 68725987057693) (lf 8523726942)) (node (lf 125906229502117) (lf 140200686117047) (lf 129757741613220) (lf 3195173)) (node (lf 12684992677) (lf 15503843527) (lf 495454789460115498) (lf 109962437656616))) (node (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 3825655861) (lf 62128917192781) (lf 8855513644349823500462)) (node (lf 12819112095) (lf 106115557187765) (lf 15101321423) (lf 141304358904001)) (node (lf 15503581351) (lf 35738356162593) (lf 1071984270166769830) (lf 3162431)) (node (lf 12819243183) (lf 128107132035269) (lf 62129722662989) (lf 126455917625396)))) (node (node (node (node (lf 145140367032329) (lf 125356808634426) (lf 145140367032329) (lf 145140367032329)) (lf 132503030849705) (lf 5436448837) (lf 139104396091565)) (node (lf 7969822186296669536392) (lf 106115288719513) (lf 1827015) (lf 132507191877809)) (node (lf 123705863954585) (lf 9298010295745849426076) (lf 141302345490593) (lf 3178761)) (node (lf 1342104577880981547) (lf 9445602264933595545760) (lf 132506789404901) (lf 3318163))) (node (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (lf 33538661834789) (lf 8707854109071898132676) (lf 69826572574767)) (node (lf 4093911069) (lf 279256166205636650) (lf 6376103963) (lf 8389492796)) (node (lf 29140078370853) (lf 69823216705567) (lf 59930162520101) (lf 3195157)) (node (lf 4094042157) (lf 15302459589) (lf 61030211084387) (lf 1245208))) (node (node (node (lf 12080873621) (lf 138553498501216) (lf 12080873621) (lf 12080873621)) (lf 252231819058266134) (lf 16040714443) (lf 132507192058031)) (node (lf 1302559) (lf 68723570860085) (lf 138553499295948) (lf 141304358887647)) (node (lf 56628540153895) (lf 105015911309471) (lf 61029808365607) (lf 3227943)) (node (lf 3288719403) (lf 44535120453641) (lf 130857655943338) (lf 126455112319016))) (node (node (node (lf 18143619751945) (lf 139654889193596) (lf 18143619751945) (lf 18143619751945)) (lf 3825655849) (lf 12396716473473078771788) (lf 62129856946281)) (node (lf 12819095703) (lf 103916399665325) (lf 140202833862815) (lf 141304224555201)) (node (lf 1384489) (lf 292768064666468384) (lf 7047274597) (lf 3350935)) (node (lf 12819226791) (lf 7969930299079227113608) (lf 68726792429645) (lf 139650057355316)))) (node (node (node (node (lf 13423149193) (lf 138550948364346) (lf 13423149193) (lf 13423149193)) (lf 132504104607913) (lf 7315497029) (lf 9298240007368015970476)) (node (lf 3959660571) (lf 101716973658265) (lf 122060287819926) (lf 141303419314353)) (node (lf 123708011454621) (lf 35738356244527) (lf 8302034753247350751392) (lf 3195149)) (node (lf 15772000427) (lf 4765294659) (lf 132506789404841) (lf 3285391))) (node (node (node (lf 1543675923) (lf 131954818023496) (lf 1543675923) (lf 1543675923)) (lf 270245118056103956) (lf 7449747535) (lf 69826438324303)) (node (lf 6241624093) (lf 104466222637226) (lf 6308839450) (lf 140754468831452)) (node (lf 1315079681447624741) (lf 96114251527134608856825886) (lf 486445941139456036) (lf 3227927)) (node (lf 7315365933) (lf 56629748359235) (lf 59930565173291) (lf 128653061865496))) (node (node (node (lf 30238650327059) (lf 131956697071716) (lf 30238650327059) (lf 30238650327059)) (lf 104465954168998) (lf 8781650092566125297862) (lf 131407411994831)) (node (lf 2080595991) (lf 35738221977629) (lf 1826911) (lf 140754603065534)) (node (lf 1324114369164197927) (lf 140200551833775) (lf 495453140528414758) (lf 3309867)) (node (lf 3154468903) (lf 3837319124235667931144) (lf 62129722712141) (lf 139649252048936))) (node (node (lf 3246879176145877762056) (lf 4362543157) (lf 123709085573321) (lf 508967238281003088)) (node (lf 35736342749209) (lf 139100906021021) (lf 1843297) (lf 1157564759124213952)) (node (lf 3837174995301750325256) (lf 141300197744829) (lf 62129454243913) (lf 3342661)) (node (lf 1450033) (lf 1663051) (lf 139104396091627) (lf 1490998)))) (node (node (node (node (lf 1417373) (lf 123158187999296) (lf 1417373) (lf 1417373)) (lf 3691421747) (lf 14832738507) (lf 62129856929895)) (node (lf 102815008792731) (lf 864792845495894168) (lf 6510288921) (lf 9445818464107209818288)) (node (lf 1008911880453079196) (lf 35738356211743) (lf 9445746396616225063072) (lf 3326221)) (node (lf 129205167055019) (lf 1613893) (lf 128108474212521) (lf 3187075))) (node (node (node (lf 1220629) (lf 1917034) (lf 1220629) (lf 1220629)) (lf 101167217803412) (lf 7449731143) (lf 110620845065368920025317422)) (node (lf 14832345243) (lf 104466155389082) (lf 6510321693) (lf 139104060407996)) (node (lf 12148121765) (lf 106115691405471) (lf 129757943210180) (lf 3178785)) (node (lf 15906218155) (lf 1468229558850871362) (lf 495455339820105802) (lf 98967321215016))) (node (node (node (lf 10671562903) (lf 131956831289446) (lf 10671562903) (lf 10671562903)) (lf 104465886920854) (lf 62127843434569) (lf 140203773452495)) (node (lf 6375596055) (lf 68723570810925) (lf 69825498701903) (lf 141304359002353)) (node (lf 100617059377319) (lf 9371810785588483047582) (lf 130857454854342) (lf 3309873)) (node (lf 7449468967) (lf 128106595147973) (lf 59930565189677) (lf 109963242962996))) (node (node (lf 88520954929289) (lf 35737953443865) (lf 132505178579145) (lf 508966138500743216)) (node (lf 53328528777241) (lf 139101174472877) (lf 53332555735073) (lf 3187075)) (node (lf 8560118009301034123428) (lf 106115557171361) (lf 62129454227529) (lf 3342663)) (node (lf 62125695672361) (lf 12175328513094859710530) (lf 130307900350669) (lf 128655075131446))))) (node (node (node (node (node (lf 40134926082057) (lf 109963645616186) (lf 40134926082057) (lf 40134926082057)) (lf 11216124835161333678124) (lf 5167996997) (lf 132507057823949)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 1080987069898670284) (lf 132507192074417)) (node (lf 10625756967207516225564) (lf 9298023808194401697964) (lf 123710025212113) (lf 3293443)) (node (lf 1400875) (lf 141300197630113) (lf 7584161833) (lf 3211601))) (node (node (node (lf 647199) (lf 138551351017536) (lf 647199) (lf 647199)) (lf 3959840787) (lf 14832738501) (lf 62129856897103)) (node (lf 4093878299) (lf 34638710399003) (lf 123709622395033) (lf 2072701)) (node (lf 1400999) (lf 34638576148511) (lf 6913024067) (lf 3293455)) (node (lf 4094009387) (lf 1459221259950268482) (lf 1080992019110232232) (lf 102264782405656))) (node (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 16040730831) (lf 132507192090799)) (node (lf 14832345237) (lf 68723839311931) (lf 12839492374438441746460) (lf 8523726910)) (node (lf 1026919682631073957) (lf 140200686117039) (lf 1062977070777794724) (lf 3227941)) (node (lf 15906218149) (lf 126457663258823) (lf 130857723322570) (lf 1376296))) (node (node (node (lf 18143619768341) (lf 139653681234026) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558569) (lf 62128917192777) (lf 9372026984762365821102)) (node (lf 10671579287) (lf 106115557187757) (lf 17114603743) (lf 141304358772929)) (node (lf 15503646887) (lf 35738221944865) (lf 130857387475110) (lf 3211583)) (node (lf 16040468655) (lf 128107668906181) (lf 62129722662957) (lf 128654940913716)))) (node (node (node (node (lf 110512261243017) (lf 126456320278586) (lf 110512261243017) (lf 110512261243017)) (lf 132504104607919) (lf 6241787981) (lf 139104127590605)) (node (lf 7969822190145161576584) (lf 101717107875993) (lf 1826967) (lf 141303419347177)) (node (lf 123708011454623) (lf 9298023808193998979228) (lf 123709890961569) (lf 3211529)) (node (lf 1342130966160048171) (lf 9445602264933595480224) (lf 128108608659657) (lf 3309933))) (node (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (lf 270246767524986916) (lf 1695823) (lf 69826438324327)) (node (lf 6241394717) (lf 279256166205636634) (lf 6308986954) (lf 8389361724)) (node (lf 55528357437477) (lf 69823216672815) (lf 55531981545509) (lf 3227925)) (node (lf 7315267629) (lf 15302492357) (lf 61030211084363) (lf 123155503644696))) (node (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 279253966913847318) (lf 14966972615) (lf 140203907735759)) (node (lf 2214846487) (lf 68723570860077) (lf 123160135041180) (lf 141304358887615)) (node (lf 56628540203047) (lf 140200551866551) (lf 56631493189671) (lf 3309863)) (node (lf 3288719399) (lf 44535120437257) (lf 1941613) (lf 128654135607336))) (node (node (lf 3246879176145877778452) (lf 3825655833) (lf 114912858317001) (lf 62129856946257)) (node (lf 14966841503) (lf 103916399665309) (lf 17114587343) (lf 141303419248833)) (node (lf 26940786663433) (lf 292768064398032928) (lf 57731273498697) (lf 3178821)) (node (lf 16040452263) (lf 8560262138234951729288) (lf 68726792429613) (lf 102266795671606)))) (node (node (node (node (lf 368669) (lf 139650460008506) (lf 368669) (lf 368669)) (lf 864788446912544936) (lf 7315628109) (lf 9298226494919463764140)) (node (lf 3959676955) (lf 106115288604825) (lf 1777753) (lf 9445818464107210014928)) (node (lf 123708011454617) (lf 35738356244511) (lf 9445746397716005191840) (lf 3244301)) (node (lf 129205167038635) (lf 5033730115) (lf 128108608430249) (lf 3309935))) (node (node (node (lf 1812111379) (lf 1835104) (lf 1812111379) (lf 1812111379)) (lf 270246767524872212) (lf 6375989323) (lf 69826438324271)) (node (lf 10805813403) (lf 104466222637210) (lf 1810525) (lf 140754468831420)) (node (lf 1315106069726691365) (lf 96114251522628260181950494) (lf 468429893160960036) (lf 3277079)) (node (lf 11879686315) (lf 56630151028807) (lf 61030076801099) (lf 131951596797976))) (node (node (node (lf 1252017190694215698) (lf 138553766936676) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 104465954168982) (lf 1712209) (lf 131407411994799)) (node (lf 4228112411) (lf 68723839311925) (lf 6510338127) (lf 140754602934462)) (node (lf 11745435815) (lf 140200551833759) (lf 468430992672604198) (lf 3178801)) (node (lf 4228243499) (lf 3837319128084159971336) (lf 62129722712109) (lf 100067638165556))) (node (node (lf 88520954929301) (lf 31339638497305) (lf 132505178595529) (lf 508967238281003056)) (node (lf 53328528793625) (lf 106115557138605) (lf 53332690051105) (lf 1157564758318907584)) (node (lf 3837174995301750308872) (lf 106115691323553) (lf 7047274569) (lf 3162439)) (node (lf 62125695688745) (lf 7181279307) (lf 132507057873101) (lf 123157516910646)))) (node (node (node (node (lf 1679517) (lf 125357211287616) (lf 1679517) (lf 1679517)) (lf 3959857203) (lf 15906480331) (lf 69826572574827)) (node (lf 10604478619) (lf 864792845361676440) (lf 5973286937) (lf 9445818464106941382832)) (node (lf 1008911880453079192) (lf 69823350956087) (lf 6913040483) (lf 3162383)) (node (lf 15772115115) (lf 55530236715075) (lf 132506789159081) (lf 3219847))) (node (node (node (lf 29138736029715) (lf 1966192) (lf 29138736029715) (lf 29138736029715)) (lf 103366241058964) (lf 7449862223) (lf 110621361574202983892762670)) (node (lf 10805813397) (lf 1548349) (lf 8389369933) (lf 1153060608667254972)) (node (lf 15369412773) (lf 140200686117051) (lf 129757943210148) (lf 3211553)) (node (lf 11879686309) (lf 13893181639) (lf 495455339820105770) (lf 100066832859176))) (node (node (node (lf 12282175639) (lf 138553901154406) (lf 12282175639) (lf 12282175639)) (lf 1515577) (lf 62128917192783) (lf 140203773452463)) (node (lf 6375858207) (lf 68723570810909) (lf 69825498701855) (lf 141304359002337)) (node (lf 127005338443943) (lf 9371806279240076607646) (lf 130857454854310) (lf 3309875)) (node (lf 7449600047) (lf 110514274869385) (lf 68726792478797) (lf 1474612))) (node (node (lf 88520954912905) (lf 4362543145) (lf 132506252353741) (lf 141303419363565)) (node (lf 53330676293661) (lf 139101174472861) (lf 436900847076180048) (lf 3195139)) (node (lf 8560081976655523119240) (lf 141300197728441) (lf 62129454227497) (lf 3162443)) (node (lf 62126769446957) (lf 129206509478091) (lf 130307900350637) (lf 131953610063926))))) (node (node (node (node (node (lf 145138219417609) (lf 1523770) (lf 145138219417609) (lf 145138219417609)) (lf 11216124835161333661736) (lf 6241755211) (lf 132507057823917)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 1777863) (lf 141303419363537)) (node (lf 106113677910173) (lf 9298023808194401697948) (lf 141302345490641) (lf 3326211)) (node (lf 58827831877675) (lf 7121298999747529801888) (lf 62129453998121) (lf 3342673))) (node (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (lf 11289668611578937106450) (lf 15906480325) (lf 62129856897071)) (node (lf 6241361947) (lf 33539064422427) (lf 123159866572952) (lf 68726792364093)) (node (lf 11409866916) (lf 69823216705591) (lf 7181459523) (lf 3326223)) (node (lf 7315234859) (lf 125907840344261) (lf 1080992018976014504) (lf 105563317338136))) (node (node (node (lf 10470228117) (lf 128657893703776) (lf 10470228117) (lf 10470228117)) (lf 279253966913945638) (lf 13893198023) (lf 140203907735783)) (node (lf 14832607389) (lf 33539064504365) (lf 139103322218701) (lf 8523595838)) (node (lf 1368103) (lf 140200686117023) (lf 1892455) (lf 3309861)) (node (lf 15906349229) (lf 1646665) (lf 130857723322538) (lf 123156577386536))) (node (node (node (lf 13745439023113) (lf 138554572243056) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558553) (lf 12396644407632502292552) (lf 9372026984762097385646)) (node (lf 12819095707) (lf 106115557187741) (lf 15101321375) (lf 141304224686305)) (node (lf 127005875364007) (lf 292768064666533936) (lf 1908841) (lf 3277119)) (node (lf 12819226795) (lf 128106595131529) (lf 68727060930637) (lf 131953475846196)))) (node (node (node (node (lf 11275534473) (lf 128655343566906) (lf 11275534473) (lf 11275534473)) (lf 106114751766697) (lf 7315529805) (lf 139104127590573)) (node (lf 7969822190145161560200) (lf 106115288703145) (lf 1630359) (lf 132507057856689)) (node (lf 106113677893785) (lf 1564735) (lf 123709890896033) (lf 3227913)) (node (lf 102816082665643) (lf 9445602264933327044768) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (lf 270246767524986900) (lf 5436465223) (lf 61030076833871)) (node (lf 4093878293) (lf 270248416591036442) (lf 6308986906) (lf 141304224653533)) (node (lf 55528894308389) (lf 69823216672799) (lf 59930162274341) (lf 3277077)) (node (lf 4094009381) (lf 125358017413317) (lf 61030211084331) (lf 125354526933016))) (node (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 105015777091751) (lf 16040714439) (lf 140203907735727)) (node (lf 4228128799) (lf 68723570860061) (lf 138553499295900) (lf 141304358756543)) (node (lf 1324087980348211239) (lf 140200551866543) (lf 61029808136231) (lf 3162411)) (node (lf 4228259887) (lf 3837319128084159971396) (lf 62129722712165) (lf 131952670539816))) (node (node (lf 3246879172297385738248) (lf 35737953542185) (lf 123709085573325) (lf 62129856946225)) (node (lf 8191210140627843104918) (lf 139100906021045) (lf 17114587295) (lf 1157564759124345056)) (node (lf 3837174995301750325284) (lf 292766964886405152) (lf 57731273498665) (lf 3195205)) (node (lf 16040583343) (lf 8560262142083443769480) (lf 110016382146554406048989228) (lf 105565330604086)))) (node (node (node (node (lf 630829) (lf 109964048269376) (lf 630829) (lf 630829)) (lf 1080961229026328744) (lf 14027432139) (lf 9298240007367613317292)) (node (lf 3959644179) (lf 864792845495992472) (lf 6510288969) (lf 9445818464107210014896)) (node (lf 864779649745649816) (lf 69823350956091) (lf 9445746397716005126304) (lf 3260685)) (node (lf 12550791339) (lf 6644342851) (lf 132506789388489) (lf 3342703))) (node (node (node (lf 3422724115) (lf 1867876) (lf 3422724115) (lf 3422724115)) (lf 103366442524836) (lf 7449731147) (lf 69826438291535)) (node (lf 10537361557) (lf 855787295844155546) (lf 6510321741) (lf 140754468700348)) (node (lf 12148088997) (lf 106115691405495) (lf 486445941139210276) (lf 3162395)) (node (lf 11611234469) (lf 56630151012419) (lf 61030076801067) (lf 138548666662936))) (node (node (node (lf 1252030385236402194) (lf 139653278580836) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 101167352037526) (lf 53331750412365) (lf 140203773485263)) (node (lf 6375596059) (lf 68723839311917) (lf 8523620447) (lf 1153061708313116862)) (node (lf 12282306727) (lf 7084410014100092207262) (lf 495453140528185382) (lf 3211569)) (node (lf 7449468971) (lf 3837319128084159954952) (lf 68726792478821) (lf 102266661453876))) (node (node (lf 84122774184073) (lf 3825639465) (lf 132506252353743) (lf 508967238280806448)) (node (lf 53330676293663) (lf 106115557138589) (lf 53332690018385) (lf 1157563658807279808)) (node (lf 128104984289417) (lf 141300197744801) (lf 7047274537) (lf 3211591)) (node (lf 62126769446959) (lf 7181295691) (lf 132507057873069) (lf 125356540198966)))) (node (node (node (node (lf 1679533) (lf 126456722931776) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 14027432133) (lf 62129856929871)) (node (lf 12483526811) (lf 1531963) (lf 15101272265) (lf 9445818463007429755056)) (node (lf 1008911880453062808) (lf 69823350956079) (lf 7181475939) (lf 3211535)) (node (lf 1053944579064430763) (lf 55530505150531) (lf 1080992019110461640) (lf 92369177608216))) (node (node (node (lf 29139004497941) (lf 2064508) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 14027448523) (lf 132507192090855)) (node (lf 12684894365) (lf 35738222026805) (lf 8389369885) (lf 2089087)) (node (lf 99517413531813) (lf 106115691372719) (lf 1062977070777794724) (lf 3277089)) (node (lf 12685025453) (lf 127007486189767) (lf 495455339819909162) (lf 102265856147496))) (node (node (node (lf 12282224791) (lf 139653412798566) (lf 12282224791) (lf 12282224791)) (lf 35737953558581) (lf 53331750395977) (lf 9372026984762366017742)) (node (lf 10805829787) (lf 95507501207548606221221916) (lf 8523604047) (lf 141304359002305)) (node (lf 127005875314855) (lf 1581121) (lf 1071984270166769830) (lf 3178813)) (node (lf 11879702699) (lf 114912455614601) (lf 68726792478765) (lf 123157382692916))) (node (node (lf 101715631349909) (lf 4362543129) (lf 132506252353737) (lf 132507192107217)) (node (lf 53330676293657) (lf 139100905971885) (lf 436900847076180000) (lf 3219847)) (node (lf 8560118005452542083208) (lf 141300197728433) (lf 7047258185) (lf 3195211)) (node (lf 62126769446953) (lf 13826097355) (lf 139104127639757) (lf 138550679928886))))))
set_option maxRecDepth 524288 in
private def p2437641 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x454252808c95170af43554a8985122a1e0ab8252950b12e43544a838dda11fc34e4a81871e0e1c37482bd05ce0b9441f86ab0042173423d869894ff181c34f4a7d874e14ea53dc2bb056602e44534a7984ba098c3ee82e3070d25162e685c68c0f181c4a24a7784e6098c40c83370fe529d606286bb0d6e1a3430847758f361dd2539c5330a6e14841d14a718a3a188c2a94a6f82be094a536c57d13c529ae1108327055929a644786c514cf0c5c3f74a6582ca096a308c01d00361842531c4c30d5a02ac27f4a61898e13240104a5f89ae279a52ec01d003e0c0a52dc56b0aa9296611d82370186011a52bc34100b2095252ac80f058a2082529c423090129461108311048d293e09c853c949b193c1a786d29497087410d87ec948f00c445d8a4694930d54523c4ef0da9291628e851f10b1290e3cd871c948308741164a3f869a096a51ec1ff0cf528ee2b485309473148c31689ee946f086c1318248946b19443684a33861e1b12518c12f046128be36d86470da128b60ac855c945700140b8499f933e08da514c373046d289e3118a20944b1b7428c4a2387fe1722510c4d70d85287e0a0858f0a81287618b86c494370c3c4774a198b2e1a7a50bc51f0a651c863908028942b162c29d4a138c06274a508c6190d35283e31686c2941b0c9c3634a0b8dbe25f2504c239047a050414d4a07813a0ad2502c5e10d51280e30d85230aa1280633684fc93ff119424b84fc93fb086c11649fb8b9a1ad24fcc6190da5279e24d89e693ef04bc46849f5825e14d24f9c9630d3527c631186c293df052c2a949ed825e08b24f5c05d011927a615f82ac93cf03fc27f49e5829607fc0b949e383fe19d24f0c6190d31277e25a851693bb187436149db8a3e173c29949d981ea14024ebc1650ac927560b2856093a71b6c35a49d18db61aca4e7c62d0aa1273611082489397119433949c988ca19ea4e3c62d0aa52716141839093870e8429849c1896a1aea4dfc5d70d5526f60a5855493770c4412449b984361a8a4dbc51f0b9e15e429846fd8f3a1bf24dac0fd1143228401449b3835e06a41b749b1843a1a8a4d7c21b049126b607b831b06d926ae01f822e93530afc1b449a784e6087415f822c934b16542ad49a382be096a4d0c7110031267e15e86ac933b0b2c3564885910a1c4a44cc30f05651bee37d88989337175c354499985aa1ab24cbc5d10d512656014863b0e4a1e2c3ca477d8f361df2183c41907590c16183801b060924f623e893c9327057c0c048f385fa23ca4c8c423083e14ea4c7c1630ac126361448252930f261c4c5c4c70c1a1aca4c3c903130d262608984c90a29261e35986b5099223ca4b2c3c312c918562148021099218524c2c4250751260e21283ac930309d44bfc00500e525f61a186d492f7129428c497985f208e24bbc3bf0ab525d627185109183192c460491f818210a448f497383da06024b8c15502fd25be0ab825692db057c12b496b8c321b124b4c4e312cf0ef424949658c92156a4b1c6190d8525860a3856492bf059412b495d828e091a4adc1c30041256618e86c492af051c2ae4955863a1b1a4a9c02906621d9e39187930ecd254618b86c6929f05042cc85f10a7924862188920929b0a3c48548f5851e23d24a5c19d05651c9e17182368e1300a4384872692931194280494785d21ada4a2c6050041250e31b86c29283136c364493f8b9a1aaa49ec6050d3d24ee304891e92730d0c47b49378c4624d628e855092670cdc12a493182be1572497c34d056924b6276892b8cb61b42494c3c10ab5249e31c86c4924b07ac018492389b61404490c4330d85247e3058020923b088412347378f361cda48dc4d30d8d2466076835a922f1b1c21e86c4922b13b401847398f3a1ce2489c37d0569244617482b4921f0be435b490d8c521b0a485c213071d242617782b4920f148c2a94905858a1ab2481c60f0041240626986c291ff191c36948fd843608c247dc33d112123e626b86c691ef0a0c12a48f584260e42479c2fb004123c62a686a291df188c36248ed851e23ae17188e9828208da473c4b90d5923961da85508e971e643a548e38dbe1aca470c5f90d691de63cc877891bf148c35148dd8c5a1b1246dc6030dce1aca46cc6e5093e139428c48d785f21ad246ac21d059608b2469c4250041234628e8532919f179c2f48018917b106c45e48cd8396062a465c5410a7a109c30380209193150429e84270751231e22788be918b06742e548c38a3e173c2de48c18c9200c245fc1ef006122f620e86b291770d441a780309173193436d86d0916f07cc33a48b58b9e14c2459c61b0ce522c6094822c915f0d4427786d8915b00ec11848ab8296091a454c2f30bfd229e2e385cb038e107401048a58cb2228e32b803091431c7c44fc0190dff1bfc389489d82ba07c244dc61b0aa5226637c8002912f000c00c86f90f361c4244ac5790a65224e38e879b0f0517fe30085ff0041224617182b4911f0c9c362488d8bc2222e16a86aa91130534443c00300521bf43ce871e910b1bfc441c71f0051220611086a290ff0fbc1f6841f090921f6146808c90f705642b0487982be158243bc7e30ae21f9a43ac7ef10e709f43de4871907215c441e486f90de1fbc13987d490df098c13487d890db21b4427857110a521b62b5857910b5) (q (ReplayFast.packedGroup 6 0x29d615e82e9107e1aac2f088370b3629d256cca8d159f2a5c4204ac791e22b1c2a8490192022b5a562ca890fe601ec14787dd07062a34420821b0c322b0441c83c113492b0630c862d0c4620ec41e82130b3a1a5c2f88abb106d1bf637e800295432a841c64a8d84361b4c36a84ef09da2294523883b0cba224e46f8838870701ec14a87ab15121fcc14787dd07060df412e8ac1106e166c562816b159e20e45468841112620f4551c6ed152d224e42083c706be2a8c420821b107e2a6c36281cf112617a4557caaf04021e743ab4893907e19a433988930d512b5e125855715ab01341d88492951b0d7c37186df0dca20f441f8a8d10692b3e2cd8acb878221ea546c21b159e051c0a68a8d159617a42e8883b114a032c557879d0e3e1d5c014820108ba19e2557c5e9155d2a3654681f103362b4e41d8ad18972265a567c553158f148c43f4ac58c3228044208ac7107a2b14566c6190c5a20ec2f885c7032a1a640cd847b08ea0084018809b0569280630c86e30dbe1b9436c883d107e20d4269849b097228043544acb8cea19cc355846305ba0b6c564c2010dff006437f875695832b0403d8a890fe60a3c3ee821b159220f437186ed108220d4510861915762b123b8c7990ee12b265608a890fe60f1c54c8841158e2a8c334883f0bc219cc5028893881a224a563c6190c462b1649488389587073c0e682469583165441c807b15121fcc14787dd157f086c55d4abd83360aca55dc51d0d4522b61c488ad03052ae63ce876e956f20fc55ac2e90d692ace1748a610d712ac62e7883a955704941594a8f8ca21b6203dc07b12e720e4130c3c10b2a21ea045c147049501ee54487f302d601ec13085290b3623ac3ee821b04c6022c4b9884114ea0e241c581f30426083c41e86230cea19e42e68455151e1eac54d8a9f8d6a20fa54dc2630c46086c362832f065a2ac2547c59b094600340878a8f07e129d615e82e905ce0b941168a75107d25ce36986d5153a13b40068a47041225ca045ca890fe60f1c04581f3042620f454d88410c4619d433c840f1546224e42086ef09e61b0c362892108ce037419688929537084c41e837f0dbe2a6c41f85d110ff252c41d408b8b3623ac3ee8a890fe6086c131808b15562a7c41e86ed10fe0af417382e5045a181c01081290a7f0e9c29f4a9f953e21043118669107e1bbc24f86c309a6281c15e82e707020b943568021096a11e42894a07870e04340898a069557166c54487f311d61f74131821b0dbe1b9441f887f057a0b9c172822d14eb008409483a70d56173429f47678c4a189c01487670665022e251800d0116023401d8385046204a40c14261906e098453a8a9d10822a9441e82130b3a0e24554c2bd05d20b9c172883f004211ec35585cd0d3d2a963118aa7107e0ba41c481f313f619d2550ca9105692a7636986d508a213bc2728a4704120e241c782e7023129d61308a75153a2104550883d042620f437688350dd220fc43f82bd11cd224e4498028954320dc28e862314e2051c55081f30cea178441f8aa38dd62a5a550c83702f604a429985e1107e2a7e17486eb10fd2a7654c8836953707cc10486750c322a3645789150db129d641b851d0b3a20f453a88410c462a345384a97944220d2546c84115122a943f94a758b3a20f441b86df0dca2a5c41f487f856a2a441c34261906e01ec251800d151a023441a810904c22a7c41f8a9515450986251800d011a0e14130859d0302060c0a381290a3a296c1d88aa084c3128c006808d070a2a3441a8a890fe60d7c41e82611082188c28e83c702d62a6c2f185e514e224dc0a3814d076205e4094853507360e4c1d183eb0ee211543cc86790eb20802130c6df153901ee54487f302d6013453a85290b3623ac3ee821b00f6210413082630492092c197832d028e21fc3d58aa9107e2aac0f98ab1042620f2558c6230cea19e42f4892100521c7c3ce8aaf8e261d0c4678135007e08c2555c38902f622b615e88b090ff166c006813902fd09862cd8a890fe623ac3ee821b009a21fc3d582610496051c555487f91d61f742cd84a3001a098c10d824b028e06040bf8385025222b4047407b8b3621fc36986d509de13942768a47041207b41c4838f03020b9c03d811890ff2a243f988eb0fba086c2cd804d0dca1b8c36f883f04c6092c0a3887f15572aac03080e505692aae15e837f155521fe41e805b0946003443f81810db207cc30c88a50cea2ab62e8883a90ff13b4248887e95530ba4554838a954f178433a86ab03e60af41c44a9f801a128c174838907160824107810f006200841de846d07d6260c21386b894eb2a243f98837153e210428e8a750f5609b4553883d155216741098a890fe62a041c38619057a0b8c2a986c50fba051c1218aab845a04a40bd4aa981c20182553c84115121fcc28e862314e22a9636282430d4529d60068a75154720f4109859d030604840c04aa187da0e6c29a4a75906e2a7c550883f05d20034251805b05660ad40ce8125024602740bf8a75021e023a550c8410c4600342f08a9a953f2a6436986d509ca13b441a8a4703ca193c1c4883d05d22a7654a883e9537147429986750aa604a40f9814702f12a6636f883f0dc620f43728a97906a2a5625c8a04952711fc0898a7e9523037c05a8118951f0e9c0104a8d801a) (ReplayFast.packedGroup 6 0x28043ee846f114e07cc10786790cea116c2e68ab304c6086c362832d065e00a438f879d0e26270446748f181621ab2453c46f15121fcc50087dd04c6086c0bb816b07120af4174883f154e23c4355446f894e20d405481770c3a20ec453820f08de20fc1748a6107161ae408985fe88df129c41a88a7041e08240548623107205dc23785e1106e163c570446f8c461aac15e838b02260434010846f0061229e054861d107618640bb88a7071128062538835015205dc17188eb07120e2c41b81f30412083c089810d00620084552846f0cea2a9c2e68a9e88df20e423786190c3a20ec1fe84e30786114a253c0a902ee2a243f9807b1052125c253883d04260e241c782bd05c60ba417382e501e21f7441f80210436098c033822d0d56100c0d88a9915b61b144918a0093f3290c01444a795121fcc03d8829092e02a40bb846513f21f7410d826315c619cc33c81f315860e241c782e901e220fc28084db094d2b8e54487f300f620a424b846513f21f7427980a902ee186431586290c3a20ec57181f30cf617342e284a7107e0ba435c838b0182106c26644a795322b6c2534ae387120e3c17480f1107e12e428149f9815205dc1718389071607cc104820f0cf219ec44886190c3a173406f80b5107600c401083fd0b8902a6420817715c601ec414884101520a5414787dd15121fcc12e817713f205ac55b883d0daa29342768a46956f086c3d5835f08ca19cc33c85cd035a2b0c10087570f3a1c4c55b803f119d02a60bb80a915c71dbc41a4ab3956620fa54ec4e90dad1dbe27286d4815305dc054883d04260e3c54e81090daa293448a40a980f620a40bb876f05d220fc27980a88edf0e241c581f3042603c43b7883c90ff2a2c1c4476f892e119433c85010c32134c36b417795121fcc03d882902ee20f410986e30dd21bb4420883f106a1dbc12e8295051e1eac3ee808b81161c4624b8adb04362a640b587110d8a1b0c19684db00521c7c3ce87130e862b8c57286ad05b6006420784130a060f5c035813504611c4610d8497153220f4033871109b610cc21d84fd07aa1a9c035822e8e23086c54d86190b9a2b6c41e80290e3e1c943ce878b0e261e545718ae5106e1ab42cc82db0d32006422a84130bba13f41e7863b0d82153c123408b95322abc388879b0e3a022c36286c3065a136c014408b892e2abc388879b0e3a1aa410d8a990c32019c54d84fb005218dc21d883907aa164c034808b0ab91dbe54487f302ee20f437188410dda20d4374883f00f620a424b8a9904261dbc36286c3065a136c014871f0f3a1c4c43f87dd0436098c56d8aaf15ca1ab416d8019057a103c1c380f10a052b9626086a7003206c4116476f95121fcc0bb883d0dc6210437688350dd220fc03d8829092e2a64109835f10fe1f7410d826315362b6c03380f1070e0af435586ad045e08b426084fb0362006438887170f361e4c38e873f0052040421d806b07a9019e24b8adb0436098c54d8619153205ac49180290e3e1c743ce879b0e261dbc3858aaf0b9a2b8c41b85990d32115428085030d82130435383a5049208bc0338006874b0f541eb839307492b8e2f585ed00312b6e2618ad785ba1ab2557c6ab0d520b7416d84c100312a6e0ee81db048d2a661978a8d89ba1b1a43fc2e311d620dc44285d710fd22165428834894f22144674177894e01ec4148177052a1eac54487f3051e1f7410d837d04ba0d7c0b58a8d0dd620fc54d87198d8a0cb419787190bd200fc46787110e261e6c3ce871d0eae00a4100845b0cf100fe01f82dd045d2a3641a8a9b1441280619688a0894f210403d88290dca20d42328177052a129c36f883f0f562a243f9828f0fba086c12e835f02d62a645008a8d0cf219cc36c81ad0ba220ec328883915ae05345574a078436098c4e0c2dd116e1ab2458c8b10a8922de058822e82ef2b6c420807b1052270454487f302d605dc2e885e1107620dc47587dd0436098c4a585e1057a23c20bbc17715b6210433486a50dde2b8445b8a8b140d2b8630c8623145a20e20bbc07b10522b6c4208177138320fc17486eb106a125c2328ae10ce619e42e681f3070e03c44e0850295c30ba454dc61d10fd23c62f486ad045a2b8411747198d5619cc47882dd05b6118437f459f80321e2c38c417795b6210435286690dde2b7457181f3070a05dc2cf858f106e178433a459f8cd22a243f9807b02d620e42cf852911d61f7454d87ab0942023c33c86c30096115426980c50a252b8e56d86a50cd21bbc54487f302d6281c15e82e307021f7453c821b0d561ab4116822f0bc217a4570c0b1119e1c5456fc7990e8a04d256ec6190c3a20ec4a588a785ce06744534adb8dbe1b94054883e958b20ec554c5d10d5502a654487f300f620a441a849708ca05ac54686d90c3219cc2e885e10bd2179c41d883711d61f7410d826312960af4116822f026a1d1c3c587190032130c0548502951b134c53ac4b913fd25ce34b84230d39240647587dc91e319d435582db04010e0e26b89dc80f725cc5628a890fe601ec12e8295051e1f741c18a75107a084c2ce8a8d1082086c5548aa1093e11fc34f85cd120223c456cc2bd05d21aac41f48f1871a23c408985510c0e2b1e28e883694eb2b1454487f300f6097414787dd07062a34420821b14ea2b6424f8ac71201))) (q (q (ReplayFast.packedGroup 6 0x26220d0c1a111991be628e8525000604d437c879b0e811c7635081330a6508660da82188d3b03fc13883688903007c186437f801a02320c1c61d0d89041e1e1856480cf019c19e8841061e1b1408380670c321202083c1071072060c03383370fe60cf44208339067600c4216830f06fe20d423b88cf0f2a0a5414787ab0fba1b1410d82131072186438e8ac10d3a1a6c41485990b9a20dc28e85310d8e091c124839d01b6013c444479580ce0ce419d803108ee084c19e8841061e1e5445886c4919f019c19b87f314ee09b43ee87ab05c6045447a48b18c3218b434d871910751e56173811307211c7e2f986b48cd71a5c222869e894f15fc414418380ce0cf4420830f0d8a18640c1806709030ce419d8031078605642b2437f80ce0cf442082b7861e23e20c1c067067a210418781070dda23e441a4177801a0fba083c83900ce0cf44208a1b1079022e2b5883680cf019c15b88290116084c2c1883c81170adc414837f1072022c033856715121fcc0bb85830afe20f441b86491182129c0c1828f0fba086c08382bd05ce0b941168607004204a434f841f0a89041e1c68107021a181c34f89910901060e04582b710520dfc41c80670b0620f42bf8837118205dc2b3838f0212004409c818282ef0adc414837f1072022c0bb80670b0620f4323866a8abf0f042af467d958a20f215bc2b700ce159c565455f893e0fa223dc32d0d8911be006808e856f019c2b38839056e11bc17382e5004221c42b5821308f629fc41b446f856e20e4033856710e215ac1098837071a2a4c1c4829515410ade0338871107215ac41b808b0cfa159c527408b80ce159c04582b710520dfc41c85830afe20f441b82130d2e1a7430382e7071a044c4b28a5286ff15d403342b780ce159c15b821306fd0ade15b82e505ce008404580670ace25cc1bfc9290e3d0ade0338567056e084c104820f107a1c7c15a8579106e056409c855f0a820efc1d380310136008215bc08b02ee019c2b3846f071a159c41c88710ad61a5c41b85f11076148c15b408b8116019c3ca856706fe11ba3cac08b04261c7e4388066811705dc033808b1052160c41e86e30cd71bb456744a784ba098c480408b80ce159c04582e905ce0df41c082e500422a0441f82bd0ace20f42bc883706f62b12045c08b00ce159c237408b811621040bb8067154621c215bc5cd0c0e02d415b81850b79022e033856715121fcc37186df107a20fc0458579057a0b8c173838105ca20dc3ee802114f21aac10d83a70b9a22c20bbc0670ace186425381770426083c41e85830af21b4c41488371082187441d894b05ce00841d385fb0a75110605a838a82ef019c25386190ace05dc17382e5004225cc41e866b15b105de253861900ce159c1c68177105215d42c1857f107220f441b89730d2e1a743038113090211042ad417780ce159c30c84a707120a540bb8aa1150620f238ec6190ace20e4438862d0ad61a5c41d85f1106d129e30c80670ace2a243f98177107a084c25382bd05c60b9c1be838105ca1f7453c802104361c74414857f106e181c34c841f11611c7630c8a80894f05dc41e86e310821ba441f8a890fe61bb441a82130c32019c2b384a7078e15fc41b879504ba0a3c3ee821b15322a6c38988cf10751c4e56d863300521c7c3ce87130e3a2aba467c5f10b8a1a6444ec43f082e12023cac06702ee20f4253857f106e1bb441a84970aea1b8c42086e9107e2a243f98213070e23ac07887dd0436098c56d8a9912462a6c014871f0e4a1e743c587130f2a2abc31d871d8bbe177400c44a7905218640338567094e11bc41c44a782ee20f437188410426019c2b3856b159a20da237caab0ab905de033866b15b205da1bdc5fb0b8a106429d41778c32019c2b3808b15c22102054c0bb0569022e33480670ace21c42c188290db215742ad815d077e00c403dc0e90569019e0bb84a7107a084c4678067094e20f4109807b105211bc14a87ab051e1f7454487f304ba02a40bb86c309a6022c41a871d057a0b9c1bd82e50d5a008425a847d0a2d1c7654487f300f620a4054846f04ba0a543d5828f0fba129c41e8213011620d410d8177071a044c08689fb113a20e438e8a0191be20ea4fdc21b123e20ec4608892923f191432180308117022c41e4067894e20f4109817700ce233e41f82e9071a1c4635a891f0d6d019e30c84a7107a084c03d882908de0a543d5828f0fba2a243f9825d015205dc03382bd05ce0b9435580210b9a1c4434d847d1069019e30c84a7107a084c237828f0fba02a40bb807b10522a243f9838d01e2019c41a8113021a227441c862d0e3a20ea44ec5930d3a25cc34b8477004200c40dd889c8e3b1c6434d82b308fa065401047198bea17dc01044a780f620a423782950f560a3c3ee8a890fe60974054817706be05ac2538719107e0ba455b88350e3a20ec456811309920e3435c81f30b9a19d238ec9dd0d8a03744fd821b0cea19cc561845b00521c743cd8755040206ac0d4822c915b17fc35a48a7832a0aca38cc21b0e31129e56e80a888df05dc54487f300f6129c41a846f107a084c1c4838f057a0b8c17482e705ca04543ee883f0042004410d826308fa1aac11688ad0b9a04a42cc85930d3605e441b88390c32051c295855288df129c41a80a902ee2a243f9807b1052) (ReplayFast.packedGroup 6 0x1614252805d04b6124c0a383b107822df62ab881e96ef20f45bb858504ea087448b86c50c321874311862b09c22de45bd881d11062dcc5984b7b857e2baa5bcc83b157220e25bbc31710312b66375883e83e71b1c18b8329064e0cac1e3821d0d8618640f988251502208c2c289dd0c4618a4410881f166a1c8455c870f0e962074567812f16020b245598b730012054c0b841f38d861864194832706560c3c1e386eb10ce1ffc13b85850c4618a442e8b350e421c3c3a58b750f6e002408a828b15c207cc1c382bd160221542c68ad896eb161413b821d16622dcc494885496e704bc2f182310a6600f45904af996e2117c4d084998982179c354445f89860b3c35640f588ca126457c845f0a02130c07a4b71859a2dbe2f486aa96db07440ed817296d706c43554b6984f603fc1b64b6589ae25425aacb650fb92ae62fc858d16aa171a539cab9113e04b45394b678e1e1c525b2c79d10812d8e27e80d10a052d8623184130ce52d7e293870096bb073c0b947718ee20e8a5adc1fb0bd219d25acc59f0ea52cee48e87ee966309d44d58b3095970afc56540f581ea2282486c72d00811e764868b3b0f8e09dc3ce4b3b967624325abc1230b912d56091853c96a71c6c0c64b518b16180c29e44af897612ba5a7c4610ba619ca4c0c005130201c401e8056895f024c2574407895e101c2594b4d82021c5c39f4b4b8a02103427f443b8b12001421d4b4982c2094a45bc21d116d2436486883492531634494490d921a135c3e286c7062e0ca419586c3169209d441f881909361ba4567883d0c5226ac59a889f14e212dc27e4b49941a1fcc3d586c7062e20645a3c28b061e2b9a5a2c5f90d7522de16488b69687105444f4b418bf2150a4d5c21d059226aa486c90d0fb92cfe16686ab034e0aaa0fac62b03e92cd61958329110510ee490843b07a91dfe2f6877e958b08845624ab78d8e0ca419586ad0d5213f458982cd081e2282529c2c501fe0da2486cab7121a294c4ce490d956e2cd413b8ab7121a2cd659d87c6921b2adc3cec79d059608744ce82ad09561b1a3cec2cb043a08bc5668b0106520cac14f879d133a105425f889f0b3e220c3a9878d09be2cd45998af5121a17ba59ec8390c4620f259dc4b913392ce606c80cf00e12cd601a82af0d46075459a445f8982117a59bc89f1106136c589892109822a7c2804b358b660632599cacd112d2cc6566889e965f16dc0c64b2d831a0aba589c4db16252cae3f386230fc52ca63f2861d0fcd2c9e07f87a0964b16444944b2387821592590c5210df92c7e424861d108d2c7601c8056963707cc1c74b19857e1a7258bc8270622200258ac1d103b605ba1cbc3970d452a861248a9b15420152589c92109f92c46429861d10a12c3e0a389c6961b00140b944098b7a10242e14b0b8be22c1a584c00507ad2c1e2c5853c960b178c581c4630ce52c060978a4095ff04bc29b4ab78fba2adc41a4ae58782164431f855a95bb21143118848956f210426b8ab6959f09dc566c21d15c92ade3e2883f0d8e28343618acd156e20da566c619159a20ec567862d1072162c56e4ab7862e206413b812f0b02290455b82a510762a8c57ec4b5095d2bee311888e95f3119424c84fc956f04bc28f82770a662adc5204af78b1220b257ac5270d452bce10e88de95e303f427f4aef8252269a576c4b708bf117c27e4aeb83fe0d9a574c28b15cf017412a4ae5858e2b8e095822c95c3054c0b9479383fe1e4a56ec7f315b305942ae4acf9076277441e4acd8bf2171435986b5117a031c2664acb83fe09bc1b34ac5864e0922560c58503fe27220fac1f50cf12ade36386c30c6617642ed82c915670cac19488a0955f0af41164aa7812e225a552c03909652a4e549809895471acc35b82fd0bfd2a863998720953f0404383873e95271ce44414a81950209f413987ba95031f0413b87d894ff29fc13582770fa929fe3dd82630f791e6e15f879a94f3110c22683ee94ef067453d4a7188c611744504a6794ce1ef414087a294cf09b4135879e94b71fec2eb87f694af0a04002817494a712e44264a4383d207b40934a1b82c615924fdc19d0e32171a4e3c523138d27b625c8846930f27b44c349f7862e0c9c3f749ed8d8e283453349bd90ca175c42b4991941a1ff44ee87fa9313186c2dd4987900625543f649738a3e14c2491c92310c2175c429493790ae1f4c42f88010a3a26f23d4c7a9092e12743d647a99056126c3d449238ba2178442849119086126c3d749018972210a3cec79d0d521aac16584b90fbd1e763c486a88f37087413789ec8f330c4413283668f2703fc13d836e8f170884188826511551e2625c88088eff04b4468471d84361c723b5c6eb130d1d8e2b489368ebb0cdc488421983be086200cc76b0031000e3b5800280531e2c01447058f161c1238bc7930e2d1c1e3c987068e071e4c38147018f321c023a2c7990e891cce3cc87328e5b1e64396470f8f321c3a3a8c79d0f111d3e3ce877e8e871e743a8472b8f3a1d0a392c79d0e551c8e3cd87628e371e6c3a742278eba089a014c72500511c5e391802880331c6c00c47158e2a0062383c7170031000e38380028e0b1c1400147038e06000a380c701000523ae28f86a28ecf188c3b348cf8a3a296a466c56914e122c61458a56911315bc4fb47958dd6)) (q (ReplayFast.packedGroup 6 0x91a07dc0fb0a052e0e2c0812f0a652e0629086fa8f3307fc3cc4b7b8262285a2fec5fd0bf600825bcc2ff06020082469c6b50d660bfc18088d296eb1ad4359853d018e256a59dc0bb0571074e0e9818a966b050429e4a7383fe161433c446788ce29cc3c24acf8d561aa416c82d7081a2df2566c6a1045927ce1a682b2880b10141d1497585b6236e2f686aa879314742b486230aa2188c361843907921b1446d80dd0ad214742f087090ef614c421c839387260ee221dc89f08750f2631185690a3a178433983c90a61236e0ec88cc8e4f0a44393489b89da196c36c450d8dca1dba21dc439086f0374441430b8492076412542c7807a087c11742a58a46226a047c2a516fe2d54163808f061625d421b430b853e1a9418286ed061610de25087aa86170b2c35585cd159e10ec23f85970d2a18645ba86c2811f0a941658ad9011e2dfc5aa829f054a1a9416383050dda0b2c193830f0fee0c2c21b850c861727cc047c8db16fe2d5414f82a50d4a0b1c18286ed064e0c3c5668013060a1fcc3d5828b022a0e3c04781bf01860c2a566c29f0d4a2b341824b0189be250a46dc29f054a1a94163830511b610ea4cec49d105110ee567843a91b7018c00782cb16fe2d544ce86ab096a173446d4acd96aa2dfc376847f0596267435584b50b9a146c08a800f11b5143656c87ae859318fc2ae42c7854a0b2c18b8b7f059209dc580881d133a1aac46a8acd166217340948b7512860b1a164cb7f16aa1bb415282cb062e0c9c187850d13e60b2456cc277160127ce1528975859609d458088368a1b2dfc5aa86ed064e0c3c2868b3b0fe524fe23b897491b71bb423f859707de146c34f8695089e043435ec20d006114365bf8275054a0b2c46a8acd0252143421dc829093a2dd4361899d08762cc2286c597127e14f2152cb7f16aa0a94286883f057a09dc5808837062e1af446d479589be1b0a35ec4c711e62062286c83f062e2064373830f170214341c6821114c1143e0978581142d10de08a828b071e06fc18580c70186146c047847f0025101e23e851a859320743fb8ad90f5d0b1e583881e854b0c5c5bf8b5504ee0a94269883f10321e5449d82c716021dac41b42c7907e09dc18b8327061e087415e82c9058e101c2878837025e1604118803d086d143e373831710320c3c5bd883b0d7a2984108838d0a1e1a7c2c58af3107110de26f8b3515662c8429984130a690a9613b8317061e2dfc5aa82a5160220fc40c88370c062de437386bd14c208441c6850f13e5101e41f87ab0fe620643738ad8854b0a9416382c9086e101c55944378d860a9421b84b297031b9c35b4b7f83ae1f125a7c2ab0347068c0c6478d8af21f22255c1bf042d075e0eb8b4f09561e32596c5e10ce512ae1658277133a1aac5b88b770bce174445b821d0596268438d84ab16591e36165821d04ee2c04567899d0d5622dc20a859f0f1a17bc5ba85af855616bc3624b75933a0b2c355841504ee22dc26f8ab2969f075c5a782cb04ee2c04567899d0d561b1c36188b7082a2acc2cf86330f1a17ba5a7c6c704ee1b0c3148acd0596267435588b70bce2aca598c4bd097e2aca570c1f706cd2a8e26486b6930304bc4ed41d783ae1f12418c78308cd07ce55184c916e9075e5aa8ae103ae2b840f9883d107e2d5441880130b0a2cc44148b4f0d8a223c26f8980969f2ddc21e84e104ee161456788371602220c164889f0bc60e8457f4b318b0a2dfc30e86c5111e0cac4148b4f09be2ddc3f9888313d62cc43d54b7f96f620ea5bbc32916e718ac36249038c1a240a59dc7ab15b30454145838a90632d5400986c7141a1b0c314883100262dec2c28981906e1fcc56c89eb0f5520c636186290d8e0ca419589dd141a0d7c2798831132227ac4fc87210f661cec399898095c32d5457082771676219c5c28824967709dc59d827717022e1440c4ae183e62b845b9883c939f148c4e74b73907e2dcc5aa4b75954622b417d8a6096e709dc2c284d316e604bc58082bd093e1e5445689db10752dce41b84d3093e1e543b54b1b82ea05c40e6820495c30f1c0f98b55107a2dcc13b85850d8e2834361830f06560ca43ff86190c4618a4390888310ba1c3c3a58b750f6e002408a828b16362b825b9cb5516e62dda5bec46700321e1a5bbc6c7141a1b0c4ee830f0c32188c5bb4b7b91c22de617e876a96ef09dc3d58b790fe6045441b828b16020af41c54b738b0a1b1c36189dd0c32188c3148ad916f220da56cc275135608745668b3516e62aca40bc3c113ad07ce5aa81f315b2075e13b8b8303ae205c2c28b7709a60c3c18b86c113ee1e9c250805d09260ec412d814702ca2df240bc1d704ee2b344d5881716ef2dec40c48178b0a0c5c40b8005093a2dfc5bb41d784ee08744118317057e2b3411782ad0556245c36280d7006a075c01488830dfa1d4c57a818c970709dc279829f17022e145c187a70d8e1b0c4c3830f0c46207c5c3c05d14c92e1618b8b7a9707254440b86c7141a1b0c19583290c521c5c39a873f13012e064a8882296ff248421c83d496ef1b0455984610ce6104c58449eb822a0a2c25089ea930309dc24e89ab020a26020f9cb5503e62b643788277167720f45bb8b7f09a61b1430c862316f61e9c40f84a507821594249814700ba2cea5bfc4d3061e0c5c36089f70f4e) (ReplayFast.packedGroup 6 0x2e404e42c784e20b1a684c6e10edd341e0e2823c9a0b1b4c65d825a9a07050459a8541084e30aa680c869063a208a67fc7f502962112053c269014d120e28a85190842120a67ec045052208e2392c7250e7933ee18880a699f317fc2e34cbd84ae158465e855c99ef0d3c15981e90db101ee076807a99eb1c943984c25984a1aca679c44707fd33c609c8a4299df197436c4ced8a2a145c24f848299d702f408b4ce98b161572673c58d0ab9246e187891a99cb18b43f24ce384da1f52670c35519bf0d4c0184cdd85ae07f41b34ba788c20e841e74b53822a1462053c2c50442241462a8b71123a0ab41558415014e17444d08bd516a5035e25884ad01ae2e9a66dc4e919b319343684cd7868e33561a2803099a708441c84cd1836a0852284c50902261c6434d4ccf81ee29c20bfc15902fd33360b3855c99971f5c11087d4982320442f0880a8adb15b42b488329477147451d44858fce30443f1443f897220d220bc43f082e1212664c15b04a5331e1a98cc0998b13b4661c6570da1330632c86d2997f07bc33143ed87da0fbc20f83ac997b03ac4634cbb83da00c260ac4ef00612dfe1108c14811f08a404741d782d6075a5bdc6bf16fd1e76114879c8cc3176c5bd465f816e0082267c65f005e1982265c4cb003a133a3c7c6a10f1d023e0b5808e83af1afc0eb4c378aee27ba5bfc22916fd1e7635f879c95c7147c61b4a5784de2b8a3bfc58914ad15be2b7877e963b19442b24405872a1012069c0d3163925de4bb803099730a0c1a18252996f0c9c48e4cb5827a29624fec2d504be27f2609c14b182526d607b89b499670be45d64cb1845a08d410f8040995f00f41184c6f96e631ba656c00504f605d2655c34d04a532a602e828704ad329e25183f0994b136c4a14ca382820a3c11b4ca1863a304a64fc2ef0d753276385800902e5326e02e8938993306742e349cd86222732101c36906de073c1014c97867a1b4a64ac56b11a1324e36f890e9923048452c4c8f8436092a3cbc7970c7932362e7867299170d0c4c649db8af2276a644c6390d8a076463c48db859a236a643c3c107d532160d681b306dd320e20a840f0a0532060d5820298ff137463ec3210d8d31ee386800898f314742a94c778bae147c4df8533057a04a411b4c758972266a639c5e5134131c62f986b298df18ac33c4c6d815a0da2635c4a90b7531a616a821b045d319e25f84bd113d31962e68a8a98c70b5c35581ad06dd0936134824c981b07dc6064c618bd207f433a447b8c5611ea5b7c2d716dd317e2f486ab035619d262ec28914dd316e09e823c98b30c7c4934c578282296262ac2c50d55314e023823c886310c421e867290f3163c43c49e38b0a278a5e6cbcd0a013146374890e989f06b41b34c4d8b9a19bc35d82bd06cd312e0798368989317ac3544c47897a1aa2478c2dd11e208d2622c5d70a65310e25685ad0d85310610d88de946309dc5184c3f866e30fc05b8890987f0a0c11c4c3d858a1fb261dc2130d2d30e617782b2986f173c2dd4c358fda205451c880e986706742e44c2b847608dc0618c2a986308dc617c2eb05da0082616c23b046e14f42a080c3084e30ae0e380208f2f1c243cb4b73839e2dca325c6a90d5a179c16789a08ac710a406380208abf11fc2c883c1093e157c6158c2d075a0c1c21385630c9600c4273851301c2124a325c64909c6114a2b1c64b0ac6078434c4c2d9856164423f89830abd30ae2c883c1093e11fc1f7892912ca1584325803109ce124c02d8c2982b2003a613cc270992298449d82f10d692a4e25984ad01aa029c5494c278d6e1acc179893a984b17fc18086b6984705742ae4c21868e1b5260fc6df183b197460dc3450da53066362891701a207444414bd188fe1bb428d478f97a21c022f7c0190f1e17ba60bc52b15993056193888f048e18644b04c138436097c1234c118c361f92607c3e5130930360fe88a0981710641ff4c09818a011a603c22111d5182e30586b4980b098c4fe4437886210da601c6dd0d6507ce37581f298030a2419b8a6e97ff08744754b898caa2e225fec6510da52f3e0028b09179e0f4a5fdc5ed17f30b5c3554bf78b2624c25fac1f9025a05ba5f9c2d917e312fc3564bef89c21b1a5f6c05f04b52fae1a1850c97d30e74290853497cf11dc34a4be58ca6041a5f1c6db0da9034606780d10d8d2f8636c86810da92f7e145805d12652f761a686d897b7094c12d8bd980ba0a725ebc28504752f560ec81cd06cd2f4e112831505592f4611186a2979f10bc2354bcd8ce20dba5e5c2ef04792f26232867895c70b445714bc785a208b45e2c1a906cd2f0e16980fd06d12f0632086f6977f135c4aa49bb8436097c4dd4bbd96ce001a5ddc4390aa12ee60f7835a976f0b541b34bb58256225a4d4c25f062226a25d9c6dd0edd2ec618e88ee975f18cc4fc4bad8dd21ad206dc32f0492036c3634bab8bd62bfc5d4c4110d512e9e01a8098974b0b6c5b74ba380a209221e8c3cf07a21274003476185c21c1c3b04ba181ca027216fc7070ec20b7a4c0c57d13012e7e17482b2973b0b8c1594b9b8442237a5ccc1e5042d2a361958a8c928318a44a04b9786da02ac1b34b958dba1b425c9c62909b61b0a5c8c6eb0d6d2e3e16586aa971b04c4168822c97170cb454d86c49713066c2e34b85863a)))) (q (q (ReplayFast.packedGroup 6 0x397e2508aa29ca70ce47294e5d8fa20a043db4e5b93f21d541024c1390ba1f4441287ff18261fa24fbc9f7162d396641a84651051392e3e2814b0fe506de6e481b71c95395e0c882ba9cab11443324e53841a0e32587cb0f04a5394613587f29c9f20a424b88349c9b1f7409787c49c9730bc1594e458d8e39144ee8d009c9320744aa87f690eb21d4134826b0f81391e22184510d35391641089550ff5390e3fd831d1041390622684510ac938fe6dc8e3d82c600c271dc191024d38e65af87209c6f1b14680cd010ff938d640f831d0ff138ce0ce82ba9c6308f404182369c5f00c40b08db99b7200c2702c5c51c0a199a0b3c16704a538b641087fb10b21e2c3e64e2b902a217c3e988270f16200252ac6ad0d5229542e88811120a208a714c80710320c5c6ed4e27943a1f6270cc82504fa1f424c8c9911c32203a712c80311161f5a711c86910ca217c3e98da9100138864088b7b0fcd387e4078b7b0fc938765aa8808962f2c5c40a47898f12204a70dc31d100538664ee88109be737cc3624dff9bfe1b0a70bc285046d385642d88df10c106b633c81ad0ce5384e3d587c50f2620620c6c2af055a07540c6444181721102708c16104b533ee41e87f3103233ec4034e0f8e8a04ca706c82306221ff2703ce070fe5382e52586a29b7736ec3e44e09943600c2703c311103138162e281e90b91380e13182790f453806405888f0fed37fe6ff86230ffa28344084dff901a28343fc4dfd82aa049a6fdc02b0ccd37566ea86aa9bf32e3c3ef4df79bce1b0a6fac8031be70c743f64df185960aba665c1990b8d292e5258cca9bdf094c0b080309bdb0c9c3f94deb900a125c4044de9901e0c5c4104de79bce188c30e88589bcf216c31688609bcb1fdc13187e09bc71b143fd862d0ff1378613588aa9bbf201c4208b7b0fb9376e41d8ddb108137763f389970fc9376e46e88389bb30314063823c9b9f00b46e74b538dca2d4a6ebc2870475375616582c50fb1374e4058905103937466d8835c9b2736dc3548d929ac707bc6b14dcf805e0d726e6c5651489372e6db86a89b9330bc11e4c35901a30d43df4dc786ee1442594cb290fd5371620c83a893d308744f44357805e0d5a672cce50fc5370e15e83e29b830a4c11c4dbf9032248e13487f2916b215443188b510cd0f8e49186aa875f0f8c20f83ae9b7b007400f830887570f6c1d54dbb83fe20726dbc9231b6e21526dcc197024d36de43185cf10cd36d637885109b6703ac2494db183de079c2e34daf9022208c3f3884916321ed26d6c83b0a4620e26d5c86710c61f443ff885d1b53186c6d3c523186d33fe67f87c69b4b34cc6d1c283046d36864358863138e21726cfc8510c5a213a6cec86910b6271c4304a45948a2144291884e8a1f21843e788530a1e1f9a6cdc237047a366614980469b2f26043e24d95911620626c9c86710c626dc42a4d91883e0ea26c7c0eb01ca0aea551c6ed16a50c962b58c7886470c8c19288828ed71bac551876a9b1b05246c5c6310aa5101e3768406867f082419f838e8c170bfc3054d37804234cc69b4d89826e05fa4bdc47f12f5361e2cc8d029ad705646b54d858b1e360e09c88c89b03016c0184bbd81fa03fc5de43358ed20cd2667cccf06d935fe2f08c549afb163c2ae4aa781262a9a575c27d15d5245627789149af712e44cc4c159af612462768d7d0d9e1b2c60a816704b6124450d4d7d9af613b42778d7d19bf337c3694d7d9af613b432e8c149af735ec36c8d7314c935ee1a98355020d35e6031829c91c7017425084930ede1b441aa88c685fb238c35b82fd120509660ad8258972b13a45ca4d77841205e26bac5d1111535ce02f8d4097db0d545f64d7185aa0da26b7c3c31adb0d241a580309ad7163c2b04d69918215926b3c05f0682096a6b2c3370569358e0f1869a917f114407688be9ac30d0419f80309abf195432980308e8b1d1438a4d5d80be0d545324d5b8c8e1b8c36b4a6f850a29ba083c1650062196c0834d59817e045a4b6c28512d92a760b380310cb62a726abc5d10ce935561618a709aa70bdc08c4d518b0a1f2a6a7c03b00d934e63278d389a9b003c1f74d4b8cae1b626a4c2851991351e21f86ac94570a045154d458aba059c4bb41bd837a085a6a1c35304a5350632d865d006134fe40c88070fe620e460087c49a7b191410586989a77078410b4baf8c6a2eba69cc64d006134de02282389a6b1294654805d15ce22c44b489249a670bdc17a8020976f051c0a58ca90fed2d0e16a8bb706d2222c4cc81ad183202b45a148a785e2229a615c285185534c669887a704d21e8a698c27f04da1fba697c7b304fe2082696c15f191533be1a98cee9a5716143394d29827215025b4c1ff16d1349e15e8c67826e08da304c6b70d6618245bc464b96ee319c3258b318c521e52325c32b16e22cc44fc864a98cf2ddc5b886c7122e13844fc888318ce192a053c311014d34961628aa8833306640184cd58da21b4c07684e919a9348e32e86d29a4305940ab85a49a3f0b9c17280209a3b0bcc17880209a370fd44504c278dce309a68cc65b0db211342b24d178d8a245c4ca4c4f8366313a5e2c1af1789345668a87c90aee213a68ac56b0b021f2a689c8550b021f42688c1b305bd343e28e856b0a61343609b823a988b147c6224d0b8576) (q (ReplayFast.packedGroup 6 0x29c3f94f63900e1fcc40c8f61814e20f27afc64f1c493d7641f883d140a20da7adc83f1076265c41e4f598b16156a787cf0f0fe53ade75b87aa8d3f1a7c4224f579022202c409878914092f0636c8bc10da90536313814c89f313e433c4f559042148c7a54ccf972e333a7a9c141052608da79ac1fd0baa19d20a6c14d18f135f60af8d7c80b3016479a4f438b0616143e1478d8f1a3d0c429478d8b0a1e32798cf3110a615fc4194f318af23cc27a8c8450ae22122439c26910e53d3e1108ee09e9b0b0444f4f4b900626c43ec482d905a20bc2bf884e9e9320ec41b89bf107d3d1e42388430fbe26043e34e599cb220f27a2c3531c21082e146800d04153d0e2c087ce9a0f071c6834d298b3634a2671ce0319c61e827a0c8631e7616f279fcec901ce1b621bfc29506fd3cf609e8542831f0d3c0c74f3b90c6147c42a4f3994ba1aea79bc3450cb21b5a79ac28704a9278622a89e0905b15ac2ba882c9e670a4c6814f318b0620b26fccdf910113cbe2bf85810f8509be137879e984719546114e13906a384c41e4f2d904a0c743ff444d889a11442ad4f1f9e3e20f22fbc1950bee171a588cb1110ad120600e84809e57112c22389d69e53064415c4f279e3a2494463855c9e4b07bc3324f238ac2156c0f686649e4320f44208f1f8c3a20ea58fcb1f10993c762b08cbb0ab5113e2ae844f0ac13c6e1d38d1c9e33148c2de4a7b833629ea10ac215036a06fc15943c99016203440a88110792204a78bc0d106d11e2e19e86d48c5b18b441c420b8416056c0c0469f9012206c3fa878b0f8d191632282b883cb1a7c34a81e504293c562eb87e49e27017c0184e1b84922b1470d4f118e8204d2787c819135e1f72664c349199126be12f89ae8d931b2471a86c9141e390a4b7c05d12dd3c3605f81188d93379c3644ea99d5220e2785c60514f9184e00e801b0c253c2609e8eac9e0f006c0a188ca9e0b30bc6188239028601140104bc98ae62f22781c2d114e13c0618c81f706d93bfe2328c0d0cf11c2e38589a1001204ac0ba4efd86a21b52581c5e716053bee07b85009df307dc33a4ef787620fa277ac6c70d860c3c30c8a769de70c7412f8b429de30e440f1838a9d533aa44204259851a0962660c34519813bbe32786d2989b31342984eed8c3620ea775c4450da133f6252810b0a2905de252847f02ed1c4e31a871294571624515479d89e61e72679c2f719f930fe1768c3e931719445fe892d0da213bc01881e70b9636c420e892519e61592305c6e70c162984304476b8dd61dac4c588f2964f39b45934e458d7e3912047c6bf011d3a2e1418e8a96c715a45b14ec78b062722285c56b1911075e11481d68a13142c28441b7803e06da6c6c5231b1934d61438d34974f15ec5d34ebf89d63b1a6f8c21d1be10cfe144833e91c7139447149f7853e27da2b1c6e31d7d071e0e385629dd306a40d889b309f219ea773c5f90a793b963138bd50aa53b8e31288828c6318c40a6890697c722e46708be2831b00d40c64ee1948a1a8a76fc6b10a7e2de276ec1411c2d30b609e8c2c9db7109429d4ed9827a2322754cea9106d3b5e05b80469dab10a4210869e9da72d544064ed196aa1f5a767ce2110d137ee0168dfa8c2f10a430b4e019c02215a6f6cded100d339667287ea8c5b20ec31688409d9b088455d4b2783fe2c9a750c8110f7e2bac4014e87908e03fc3d94bd782822f5a1abc02d06ad2c9e750836d164e1f7a208c4111d0d3b2e43087cd14e62082764c02d0056198a763c6e51841262629189889d8b214c405881d014e1fda761c0e301d602326e9cdd30d521ab460885e1058a208a760c3470061083e10783869d7f193c1a286d6923b201c725891d0fe515562aa82450d453af64f688628f371e6c3e24e2586a61b4a6eacdd51c492b661658ad89d7720fc41a8819100e294c3d54eb98fe620e440c878b0f892d8e3138c79039a19d2336c6270cda2d8c4414eb7893620d275ac7df09361e826f9c7d704f21e92534ca691be6200a759c5ff0d753ac640f8a1d10193abe2528293008a04442374d7784561a8a0aac1551aed3ab60ce81269d57130435440bd817a02fc11c4ea9907a0f2441f4ea7893e1462752c85710be22243e9464583ce0ad2284c20d0c8a14220c7c18f05653a8e0c285c29d430afc13983669d3f202410e87de840702b41014e9d8bda14cc0d786aa9d371bb447a4e99800e0f5a74bc80d120a207a74ace350d893a4e3bc83b893b3006444f8787110611a44ec4e9197be1f5a217c42f0aa13a3e5bc86ba962b03fc24d8c830a06102c68741cf962a1b140e781d902dd3a3614183bd1d1735846f74e8989b61374441889f09860b643564e87882a14c2636c2d918da1ab25d4c5eb1752343a624c4c118913a16376811512f5000600083b89d070ba435c4e8181be02d408b4e7f88fe127c288499d933a1eaa73ecd6104a930ae6158dbd1c2d39ee13e827f0f3d39e6406862d101d39de4038a1d1031389e71387d69ceb204444787fc9ce709f44104e71808a08fa737c7dd04c61fca1e9c7090f0e0f4a736c27705021e825aec14916b90f4e1e983d5081611aa680c6c70d8634043118e3485cb0b940dd82b29cd7379c3624e698c9a1a6a238c4710d35399e09185c69ccb379c51943818a220e042894e63852234da730cdb11579) (ReplayFast.packedGroup 6 0xeb61d683e896eb2dd43594435886a062c3a984e100513b0676086d49f27045437683909e17165c7854f919ebe13a27c7c20d068a0e3a7c5ccf312753df61a18ae899a71f342eb87c885cb10a40e382e4836b0e1c66981b50565334e10b81df05650bee53082fb19a513a64be8ebf09d13dbe08a84a50a353556189831505823552738c2931ce13d8e35b819f0d69336e1808cda89d313a40184a49998a331c524803085ff3d8c17f83011206300a7b1c6dd1d153c860228f20980729846014f21850e08e2765c6dd09993a2e35a86b70c1e29826c8c60f1edd0f661ec8d909b8f13a46e34e75828608da700c38b0722078c10b4dc789d600c26ddcc0b1865010e03880730066010a2acc1210ab214f2217c5690c4a10bc3394db58a3a0542558c02d15610e7e37e839f113d35ae110821b10260bb43f44d598b8e112c2e44d3b8b8e172c20e83fe9a0f07fc2be816e86b73e2c41a40e785720acc073835a99b7184435a42e5856a0b9405d8020985334ec1c74119817a0462604c19d05710ca631c83290d89243e29286a28cff1b8466d4665892a3e3c4ce86650b1a04f46b589290a7a003c30c85cd07de115433f883d0ce616143e24665892a3e3c4ce8eb71a0e1994249896909a6139c7c88e088ccb12547c7899d1d6e30a42c8883d1a0e16540078567091a19940b28125024215640308a59005a038414d8f7d121e0eb41ff83eb0b9611546db8f210ce5199624684951f1e267475b8c290b2220f46838595001e159c2b2866500c23024745828308e6094c1f583ad1306371c7be4c099abe18640078c0908aa3562604c3eb130630246da4d599d9619cc33c85cf1b75199630c800f1d6e267424a802d0056017c07080eb01ca19947be8e33075a0ffc1f584551ab2243c7008e750ce6178441f4d59853629645ab85cd0ce639d2683c99d092a3e3c61485950b223adc2728d891a0e15946a08d731d7e03ac14d8bb314b2048c6c78f629a0f05942ac806101d61b62614c3ed18521582604c3ad1306109c7be86bb01c23562487c2f90dd6243c35a8c091a0e29827c8c6190d8621027b1cf63107d340e2c78d02921719444858b1c9f1f0f044ce4e759cea21a27c6c85709ae210a7c5ce5909f93e2619d82b29f0f0cec0184f858b26084c0bd4a2d8b2628b27c1c5f508fa1a527c0c5930c7e28b27bfcd1f06760e32164c15f0b260b22467c14b119d30763728c1c9ef720dc2bc883c9e9b06d410b4d7d850e2b9a5d1c2210ce619d422d8ac306462e8c4414a83894a0034541490b824a172a463c59b1e6521e66be844f02be21e446380eb04ad077636181dd0d8d0a5614a890a998700c42748cc286ff0dfc48184c905e61ada781c5f90d6614ec5bac42516e93bb6337836e9d0f1adc26488ac823b3bb441e40c986ae1b4c22886d48143028408e80c8956300bc1ad456d8ada154a4dfc2ef0d6a1adc481813d1bb107be27281ee93372ac441b4677937e266c05985cf14da187c33b47618bba1aa2118c231045a02bc0d9876087a700141e94df5928618dc21c85568c031b7460184c70d69152e300837e8a9315242a5854f0aa92a0e23f859d07dd22a6109859d1505180645486009b3711fc1f549d18c0627420cac01b032a33e238fc6e90e3d364e4d68f011e060dba6c4c49f0782124a686c0c709a1107e20f84250a2d33c60de8386889f057c2c7844f1afa29946788f12975b0be43018bac822f144428c80c1022d322e0c482aa98e70b0c7a64c6789ae21aa61ece8710412ee63f78c3d0ffd2c5e15c82b301ce2ee253ec30f056627de58b89f71be9296e52d87fe937b26f4435497189ca14420adc15b1915259e239851081bf02fc06f811a916b204440587631019221e2f18c728c031adc3008a6088df200442f814b191d050e0a1802088db0ecc1da888687c3048411b43af887e20fa1d5c3e100250dfe35a86b305e22982107c93110f20d0446341818042240c53e41558946060414a800d06fe04240aa820f0302259a107c20f001a0eac53c859b0b3a16542768ea8875706041bf8109001a0a540aac13702aa00c2107c46f1b110606251846f1b1206020cfc429099906060c0819f00b60a54006820f00b6017414a813702aa1c9c1ae420f868a00c4662837318cd067e251846f12e2083c2cd805b0b3a159c14a800d148a067c09b839b075e0eac1838155006222d42768b531b360af423648b5948a133c22984e31b2610fc45a446f852a0114087846e8303016c2518295001a06040cf446d9a8e22d20cfc13702aa00c41de83eb08da34cc11b4181852a060403a8d0c830325c42cd830707560ebc107805b0b3a159c2518295001a11bc0228181003e04dc0aa80311d5213b46a584530e4e08dc6db819f0c320af409381471ef53df623c83eb1306144a6c4c13705f2366a4b8c05b09460a540068137185a25c401883bd07d9083e14a800d0b2a36220c0cd33041e00820aec15d041206027bdc8390d5631e442a4caf84f2087c6574d77988a147c6bb89be9ef3163429d4f77888a114428c44c7898e2de27bac6cb0d9a03ba7b9c51f1371033606780cd04913dc624b88329edf050c29e4f6d8b1e2cd27b5c34d0da93da63e082810f4d19de2e88c0d13f218846ab86770b062b3a7b3c6a51b953d965678a3c92af255c12341ef8ede07bc36840a7900e))) (q (q (ReplayFast.packedGroup 6 0xe3c0e38d629f7f007c00d84d09f37200413587d29f33117426a84fc87e30fac1f883c10b413e5e22e861f047501ce05580af00e538e62ee8e389f0b336c7b14f5588f20e9c1f84f4b9dce17e429d83a702463cfe2e385c908960ffa78bc1250ac13c561598b1701ce07ac2ae4f119ada0aca0f2c01f0852079271ec55b0aba0f0c71e4d71864203cc6b845878b0e07ec2f489c89dff2174433861b10c522d649b888f116922fe02e8ae7033a35b404288bf0892172a77ec7fd0ff6280c3fc4efb8fea213458f888e96d718fc2e34acd85b62dac5664ee385f23afe7d582368f2b31f44fc8baf0f2906360c6804088af135425b845709f933b62728cec869f1b44369834f12293aee2eb8a849d43371c77e80309ce7189c771476f89ca193c326868300621464071876e9cd31b4c368834f1b8d38963688e251b8d337e5ca8f9919bd0bd6086838b071e0bd410b4e5d86423c5a723c28912dd38e62ef8a0f11ba10ec4e74ad7897e2b5a70cc47717cd296e3708a4d1b8e1b42345c10d0dda1a2c23e8f7e89d713ac52d4def865e2fba6adc05f14c9334e2c88c43878227525f3c6e31cd126f637688c117ce26f252dc3471ab526f64608031041a1a5a238c1371f090dc6699837108e119ae4de8def1886334c1358a5b0cd628a60b28ca88cd7310c4de8cd304d6296c70c8def04ba36dc2e68d7d195204845148ca91afa0484633805d0cd60dc411b466b8cd6391c04285a29a2712945e84c43937a334c13b8e388baf20ec2eb8836937b1f444de82770fd126f63e889bd04d6296a4dece191bde36dc62186e30dda26f44258c97856e35f2621cdef1c32310c633cd611af9310e6338c431b6e37bc68985cd1cba32a4042814708a2325c6d04e5d80ba37ba633cdef19363862621cdef1c32004c4318d7d13d60d0c42583af18ce310c4de4e199c32334c72e827d1039397666985d71ce538e678a87e09bdf397466982810f66175c3d742118dda34cc1c58389022608440104daf9b8e1b5a64bc59108ea1a5261fc6e30c8e325a499c4d71419224661f8283066e24cc5d08890977704347cb494389fa13fc20789b48c6f250c31b8bba997b32f41294d5381a2041269cc2630436036a680c63711c931f62708c7c999f04543768294998f0c3c2274cc3863603cc1b64c8d89ba3bea2bdc57b08ca303477f867b0c5627e44434c8b91561a844f7454d8d4215341254b27822a0a2c1c74b199b8e24ac565cebf0061253621e81d113f124e610986e3068624e4529894d01c2354a529c34305120e224a4c4e700b63622483cba90a16228245cc5e505a204c456688948f1318ac346c31f0d8919fe26e80d109fd083e2c7820f18b917f636e85bf9986331c6e386d48afb1d340a8439f96420e7c298456d8afa07fc4d68b97199e27e44438a3c8ad316fc2e086210c3e38e2191c2210e021bf439083231915132e3528788890b1afc680442f8a3a10ba1f0c51d0ad909be0748f3e847715e4646414d892e252208dc5690299022632885c4809334e412b82551e8a04841a1834d19c224540248a5907c230b404284851a4222e46de4085877a128c24940499a72095c092825519c201240508355069a3d1448a8343061e055c0b2804b04de046c11d80850112128c009426f824219fc4b48906847708ec13788390a463d2c3518e9f1f36201c59389b11b5e1e845f18a530fd108ee42387b3101e1f9458c8820814317f46ac40499a7209541aa834d04ae3d1448a8ce106860c3c090812502ca051c00e823b046e12144b483bd0926128c02480a109961a9445c8def1b5e20e42b882a51075121646483a91a42150c3468cd8847734e412b8f45122a0954670834d06860c3c090812502ae05940a382bd018608ec18286a5117237bc24249079a422322242cacb090a241a565cea1043a38547508acb0f962bac40f4acb8ae20a947aa8acb0f9937be7da8d589a73017c69c834d195604946858aaa9a73017465a8529100e017c02e848d1d761b641298def0c32350469c8657028e3c44483c7e310ee241c3f24f11907208745004ebb861e0d0c1a98ce1020e1eac3ee881904e63c4445c867f1d753c4615f821d04e620e441e89b1045e149401e86fb14822bac5e38f1082f704e40bc817b0b3600427dec49309de13b40cc4fbb88aa3ee607885129f6f11cc1de83e89f6b17e441f44e98dca331c274487d801a21f205ac0bf016a3022796cf2d10d53ece0198c8e9987331c1aa8cc2824f04f40934fab87223eac1c547898f12308e62a881892ef308c4bb4dfd827237f24bbc0310ca625da4b4c49f12d13ebe19b82e9128e3ebc35a4fb184a607842744faf88520e2c1c480c1038200827d6cc9308521ad27d5c1e303790c0618082388c77008c012863a9e4f0cf41c544af81da3c9a0d0c76d0ee61c6c4fc8019034213642574fa981fa14027d3c34d1ed61b4c2288ec90cc607a44f982bb05e602727d2c1eb02d13e8e018827b80b6124a13ac4e50da109be13a87a704de1e8213ac27b04ea09c43e0427b8fb209ec3dd4cd989da33620ccc1991a75382624584ef0d9638227d0cce11f3f0f0c4eb4db39086211c2e78848813720e478c883a80f7026c03d8db305693e7648a8e549a370fdc68d4ded9bda21027cdc7bf043a1eea7ccc6d301da1b427cbc34707193e5640a821d0fd5) (ReplayFast.packedGroup 6 0x1de433881310ba2bec4354075821e01dc03a407d8aee216a03bc2bd075e1ab441f40758886007408787f3182e05541488063046e08e409e812300fa01dc0848075013a0ec41e083bd057200c41bb83450db207c432c8f4e80ef0484091801f003a0e1403b834700b63e2404f80ee80ef0fa427885a100ee335c1f5838680ef128c1de808500ee0fb2278c6e319b2158a1f4c3c11a8215921c2c12102460074278809d05720e141e08d690dde3eaa1c2c4a300c60e141bb83b1092601dc1f685a107d217d46e844f18946018c02d8f8909260ec41e0837680fb0484091806300fa14ec27880ed1f120e2c1c386ef0d221a2459285c7070913c604e82b909e114ee1d784ed122a13bc5938fab0d9638240cc85399b9636aa03ec48b0946018c084807d013a0fb415c84f109da245459383450b42382469144f189e211242288e410b960e12221c291046e04ec73143eb97321b621f4c38b0d260e1a1c2cd15186a070442043779a2a24dc0e081f1901a202c46787be838308844478a0d064e2b145c580db087a2a8401480390ea61a8c53582b1034a2cba03ac4a3092601d411c410f85f235141f482f9094605541488979046e01f403a810f077a02140908a79088611441f585391b45043e1f4829112f201d417c82370212043c0aa81c109461fcc278803109263d8c1d883c106ee0e14090813d0246345461c81f10c3222d21f4c3e90a75108e0178dcf19e10fa60aa82911dc61abc6c885cd03820be44bc8237008a07144818e630242109c2118df107d20f0470c856487d304a468a8a4507d20ec429989371f1a37da29dc15503820be43f982910d7625e411b8045099a007c2108425083637c47338e050a761f1c4228847163e369a29dc1550a7638141f483b1027a16bc49b43e989460fa409e85a09ccf0be40aa82910782048409185650b9238665cc8e039e4a0e1a6f8c4a3077a04841f483eb00ee0214228813d1b4715942d041c185f20a440e044418dc60a4447d833d1b4611046f2c1090139077e0ef8f4c9b470b8c7934d9185f233cc7594d458dd233cc7b14d138f8a161441e4685894a1a120e0c6df1ec61ad40878f8b0381305e7288c169a1b173454241c1872207047004aa3894a04545518bd099fb3efc7004b53822a0a4428a8b531ede138c23c80311a663bc267dc6e509ca1452551c47f1546358c677c4e309ce00c2342c11502aa0a4437586851dc53356148813d046d305e0aa87c4981f045468945638ac600c24e5c58313952f9e187896b13ad2dae2ac8560916322c44608d44820f13946c48cef00be041a5b3c6d30da236c448a497d92fa3d7c48a4b5389ce33f2474c28f11d216640a082f711952cfe302853e91a7050446985448a8316341e0856102421502599c4a116a52c9e1a286e31ddd2b661a8894a8a77159c29d886c959b00ac0168f1101cd2b2e2f0884280172d9c0054a5b85d21c7a459c57111652906090853c94231b745ba8f7892df01346c448d58dc2296c526864d1d410b9617286b4916f0a344b74745826e2962214c42914221b12397c47d0dda3e3c1a38dc70062145c2148be68e07166449e468585f62f422d9c2f91b4516be26b8df68a5704842b044eb808a36440c042af896a0a562eb86a8846717c45b542019dce17e429d8b571e9637120d3c1b914c1068e02f8d5e831b2dcc10040b1816212fc25e859e81631ab435482d90bd6167a047c1a3108202c40eb82cb043a2e3c35684150362063456c808f04ee22dc2d785ee831b0a54058c21d059608cc52081d7171e1ab420a80b1031a14a40d387070bde1cbc13c86a30b660abc01a8040834f08741658b3f061e1ab42758a410d4a09dc4d3826304f21f1447381a70fea1fbc6678e02834f1eac40c83af04261bb4593418d8596290413c821d0d462e3c2eb85a9059608cc35680b1082a13ac52081d7045206342f782771bca069c3e282c9055e213c01a85250e061cbc020418d85961ab40588b8f082a08744ba87070b3e1cbc3a9818c89d720f40ebc2cb034619a43568b8f082a2e94554821d097e2104383859f0e5e1d4c0eb8295148208cc13c818c852b0b2c35684bf171e105410e868483470b2c10e829f052a13ac5c786ad082a1d1446a822f116e06c42cf87470ea620f455481a3006a1a8c2958b3319f614944decc151071068e165821d055a37c40ea81a28e8b09cc40c4685895e1a8a341c4e50dca3cdc34145278dca194466a44eb9f82149c27586838dca331456544eb89d620ea293cfc10dca07ba28cc83d0bc220da275c2cb171e13ac356429585962e3c35685cd0a320a54275c4150596087427586a28a33206416586ad171e1054334821d04e61a8c11788b7159a305c38a85ef0a4e16cc15780350e0113ae2ef874486eb1b847c842959f82087414a837510a22b643e68ee10b2613ac4de43759f821b843208cd4852b3f0416583750252290473386e1052a09e408a87b2852b09dc13182790f8a1fec3d9834305290dd67e086e10d060d1c1a280311b8e386423b864d06ea1a5428b8519181e150a341cfc10dc21a947e185630dae193401885430a7a1b84086841f0d0a1a0c5dd8d0d0a2d3f0e2728fc09ccf19047334fc18596351a3a2caf50b662a9c15744af83621d14295444d889a12ba61dc593187514ae29581349ac7083437681151f26)) (q (ReplayFast.packedGroup 6 0x26e76b8c5a8123061404888d51b8e2f7441f8d730c3220ec41e85d1013502461a68685195620fc48a8bdd1ed6244c02f80310c9a1bdc448837d125e02445d080a3087e20ec6ee86ad05b6265c42d88df1b4a12c2489c6471a821bdc07289129a17342c1594da5843e35a26d1c6e10a2d364e13f87b8983f191c71244ab89560e3a495cc1f125533d67ba88a4895303f425446898d12062a34ec8190fba097c7878bc3006e1a740208cf500a9364622884450a250c36063830c8d0b04943428aaa9adf303412f836f1e020b444504d6987f20fd444b444b896613d425840e79cc217242e380e708963c425c6c273171918863108ef899ab04bc5c18a31045a02bc44343ab8756021a2efc2d504e6266435584c30982177c5a1889f18fe0c7c66a4b0f82d615dc14e8b0e9a8b01745328d6f13ad09266418eaa806f00dc1244d23850e2de47908e749a230a1c0244cfd9afa338402e84ed010913ae2c684eb18b533ee2c28174942f04a450b42178db6085a3c9c287069a3c844978ba104a90a865b482a10f2523fe3288c98889b28bc22688fe99e31b6c51b4cd9843e1c0266bc58b0995335638984db110518ee26e863b0d851c4e38986c2983f307c48a492b8dbe307c4958ec098bb057c5f28d6118b9308619b894a92bb25745f24c1b8aa6155c29283b885fb1b7c17e4a6389822d34281492783ba298a336c6250cd9193e196892689e31b8c27889150c9e306a278c6e3184213c21c2c6e905f20e12668c3af0d5132861418d7d11ee0e1c02f81188e3f0be438f4c618506094a61ac6df149130760ce8d5893e727cc5ee819b1229305e0ce8c3891ff1b6c47f4be394e62da46aa87928aa3188c350821f0f1211b42a84bbb82ca06745f28f10973303cc028806c972302dc5e54b538bae315208bc47f093e045a4b7c96f135d25fe24e897e967f0a1c4848ed717951a1634282ba965f0c3c0c1470384261c0a593c21b171528e62bb8d8d0a4618dc51c88dd141e03744a94b2588f6220a58fcabd00612c6619c8f86961b084c1478388960b04f429e48d7835e06ac3bf46158bd6227a082c0cd0209141e3728c1d1631071637581f311ae141c0e2861481c30a0c6b083870232038473e472f8e5e34ca57bcac90ce902ae055850295bf147431b8906885712d42154ad584263e4a563c05113f12b1618d8882956f1b742fe8e691f4e1b5432e8dc695431b6c7af891517c5228e6d78bbb114529e619e850c94d720fc4cc881882ff04e42c7817e94c719fc5898952866b00a419a41878d4608940c34a4d9a46371a523ca6309fa1aa43568ab7081e3442226c58b089928de66c8a4d148d085e30482ef1ec6085c0918dd8943739ec7b44a0d863603341b449898cde39cc067c367019e0dba4bccc6115be1c524bbc72104461ccc02a4963829609324a6c10306dd24de250811519f524361408b0c836b045414382e3066e0e2c37681b491eb09a410d822f178e28dc34e87150066243246cc4fb06de02cc6c948d18cb22452467c21b061522d6014875a915b0a0c23e84771ac2084244cc56b189e2f14468476189821d8243ec7f31c963282433cc7d160227e2418c31d0fe50926019824889c700c427181168e87171c668869a8e2300c423b84e31cbd05a60b48fa503da29da382c6511f422a3a0aec15d00611b461678ab2830f16ec2de83f907ea061c44b46cb824a34ea349c34d14ed12ae255838a8d23181476d46898e86220a342c0b9174116764fc83e88afb1c142be4405904609a43fe41a1885e186c4c48f19160a19d40d08404841725341b6417780ba12942ce8177041621f408583bd0061185e00989ea8bbb18a444145af8c42346a180c0c50601131e61284c711591656390874b029d0c161a48b4884a3038418280bf061a027471d82511cad158e2e7881c8a77073456445398ca6172a283c2f91721050e0a18da48a0b27e441844cb92ca23046668030895303dc606447993ba262425486a8888705041428b3f1861108e09582db18090fb62ec823087d7189c77c43e98bbe17744d043c9827a1c9a1c2c71111e90e06563883882e305c40b981a91cb50dde1718f88868f132c35443079e5e2bdc3e4421785de2cec7b141f185f21b7c7c2410f8b2a25da03bc58d0a7901d603a80771292042427286e51a821b42084c075094601dc4a486850fe6305c08482bd1a660b8c23c810f1b120e0402684b510821ab45628812821f0f04087410980ea042403b410f89c600c442084d312c6286a084c3c112920a44551811502aa08dc679813b013a048c09082b90aca108c5cc8d5f1c0501de148807515461a1408a84a302aa01dc17181f10dca042425a8fbf19aa168442086170a72398410b8387061e0cec36280310c323edc18385c4821301d41488aa300ee0b8c0f886e5022a128c08784790a260424420410f80ea1a141488aa300ee0b8c0f886e51e0a3aa2084c4d309ce138c6fb86c70062066c44c407780ea1a1425187f3182e055403180771a6604240878cd503e21b9442083c906ee2b5456241f18d0a04542518155052233f45a9410f894614142838b5282131fcc03a811511b220f4403884115f620e203bc075022a128c23c88d900ee144c2698dff108101de60b87f300ea1a1408a847911b201dc251815500c612d421286ad057a33542d08ef706ed) (ReplayFast.packedGroup 6 0x172e56c88a5032914e61ff85ca89f73cac29c41a98976383c0d489b309f603fc33d87b483230644794876f013904b66b68a64805f04b4299401d805e00720bcc13702f1078e413827d0fa505e60ab8a8704ae05e407581e306b1189628e862511c903e607c8c0c8a2f250c224c4d911050c6618c8ac484e709cc5e188f4816b11dc4fd88c5033a02d417384491676145a61ec837070214ca32cc19b0cb2171a21bc47b0d8610dc3624bfd82722fde0ac8eac8bbb18ac2ee4be394421f7a4f0c6c313c213f25f0c537035e383a531c00d0b36329a4a0c94108ca125c53a8adb174a1b1426e862b14c62cda45ac4dd09b61b0433c81ad16e622d40c641a193b6343c0988b6303412f7613b87c492b7274c35487e883af21840eb880e8d33059c7898254890f166c527419799c22eca0b0c1971c2205845a4805d12b50f6627384870a2508562c58bf71eb208541ec869897ab0a1c7824b0783ba1e521e2c3c50925256e0938dfd05391a46063858b160e1a444ad47038dda1c0a50cc47f143124f62cc86ed0426043449e8f7e977b34cc23e8e5e94231b747458c030386007c5088b6b8752150a4eac05d010a3d143318ce10db126161d38b788f9b3c2c7838d368d9b0a1c616458f8b1e293a344c3a9130a3ce22eac13d160d173e4ea848f14c910260c28b9c83ab075434442a388060a8c2044563847208dc76b819886a7163449483c116d50a8e0c28d1d056507a62ea85d31341072626b8a468333048c15c419382461dba0b6c2ef1872242476b81230479047e3748e82813f0aac1588c73012a220a02ccc15177a21b42e687dd032607241a981eb1a92158c300802f148a066430c81ed03d231846a1825b1872016412e804d1b66027c43087b510b6214c40887cf093603fc19285db00e205b41b6836f062a0a8c1618d1b0b85027e6d98059013e1ebc4058be30f91027e08f85cf013e1f3440781ff06de355433c419986a61b640b0848d04b500be015802f0cb206622b1c02b005e17346db86591995064e5de87dd0326146441f41938b9a0074566411f987a173c3da80ff1091027e2e788470f662da43e640599046158c410401d8bfa292448a8a0b0326195c45286cd17da016402f825502422cfc09285c907fe007408f809f19e9064e48a86d919c235642e2812303260ff40108dd91d1d2ef607285d7154220fa5d0c4d911412e567a187cf0b1220ca526c6dd14992b364cd883c949b293436a4a118b1a2842223c6510112171c091844707fe10642a14447888e049458e40e98ca21b745ca80e917f92586026805b049635044b04797896e2b320fbcec7139607dc3cb452b8b1a0f042954abd892e119455e8ec685531a842e082a909612e665cb888713912d862918bd51b152c9e291862f11c92bc660e88bb12952ade0918542876b119424b8a730ce619e40fb83d5076a2adc26c87210e1e2bc425480ff16c23a62578c50319062b3625d8c0c87ab119433c81f7035a29cc24b83d5079e2d845de814d0a06136426a84bb11412af62548502956f11942808aed09512a067a28914946b0cf44a549ff828e1222172ca4b05d20b924e9c22904f237cc04787b6931b164465e457382ca32f22a8c675081e19e20f5cca903d635f2103c5730aa106360c6820692ff0a0c7d8492f89862bc223cc5d108f122461a6892e8adb1b7c448426584ca15b2214c421085125f61318b2685eb00ac17a48b189722412368c2cd0da10dce2c888b086e30dcc1b8427184e235c245cc273117102a606380a892bf3384682490d8b122432382c28112fd099e1338b988923124438244438b2e110a3b7cf8915991a06340876e83cb10840f2493984ce330a1bac37512710bee37582fa925f309c55b46e38dc625f212fc25f18d123ce1418e7c91230be47d647a783da3e72367c64719d11a1636e8cde8c9b23045fb464193fe053426184c1174a07740688b368aa7190413982790aa61e9a320c7d904fe1e842a9ca81116e21ba244c5710aa5096602e8258875f094c141828916a90eb602f895e851b211442e84b91d2d094645b8eb683cf03fc6a740e5851a190464c825101ca079c41f83af120a201a186c3bd19c2096a146c5cd04a20394668828c8607125472783bd07590a36128883e84df24543678abc84a3190436d85f318e2274c137825111e509be36d8c7104de33c432080c7060606e467c426f8be61b6c32086b5184a2de4128c41b0b89079e278881881d328d46e381e71a750396370864104e902e66b9834d0172039415a82bd11220614048848d17ba3c4c30c864d091103961a680b90d0a22441288185024603945d08db9003a02dc68c8dc901d2024430c864d1b6e29142de87cd10a22e0c3f2425184a224bc1468ba084a30d34543848d1ed62f741428685131a2244091819104a20c3402f826e891336dc3558f40851b0d34543828d091a3dac5ee8685131a224409180e51d0202ec137cdb9091219346c886f681730d3412d8157017103a648a8bdc81730d3412d8147012202e40928d0b057609bc07488d517ba18645228d150aa6217475d884481730d345324091869a024412d8aab069a024412d812501720d3415d8d0b1aba09ba05cc34d057602e4048825b0c0e35cc48a8be1148135ce0488f449227055c12d4091869a22440cb80909123363c685437d925e))))) (q (q (q (ReplayFast.packedGroup 6 0x20843f7881f18821f621f0c3d102fa379c0b58e950ae21b245d887fb1dfa0a940c184390f120c842ca43d182fa379c71b417d80de01e42a083a71a3a0f42075c06f093e01e41e382ef07a203ac7118de702fa0f7641087ef103e369c3e0417d9bce05f410c857111de2cc47218a7d06420c7c2918a03030a1c842e183991d2508664ac87f882fb379c4ac87fc81d70bbc2cd88c70282282476b890905721914558891904320494018817d01d6124c1ee8d2887a316341e08f171e290e4e2cd8bd702823b740618edf1206234a0f1c0970df106562cd8458829f17e40ca85c714c22adc78d8b4481cf01e42fc806f0b1a3de477383a71a3a048c073413f93c6054203cc819029e20f4037807904fa09fc09f85530726078c45b87b88727068c1c9862307a228743df88b70f490f4651989fa87270f443d8413f829e09a403c825d107a01bc4008e6f10e60f8413085ff0ff2188c53482ef193e04fc11b414f9032053c42041a3902e068c32a8cee829f053c0378393098a39da0d1c81703463622262c619102e2cf21e8c8b70f950e4e4fb898714d2134c59e8619078236242b2804d028e09343f9414f829e21020dbc05d12d235b412d414f80de06dc41e83d108c220dc1208789166231f41e38b3d0d8a0c3c4fd87210ef21d2c1c088390fba12243b1839313ea053a230cb3d040d0f4603c806f014a118440b861914660f42230c079014a01bc2308e490fc21fdc269831d12dd1186037807904c202941e0883d08c2186410344618aca114e0a381d4886b204444087fc87e70db46408368827f04fc53043e19a623abc43940d38aa2034a0eac7c51c9a341a03cc0790327064c42041b790da09843c641939e3e39da03cc841159a01bc03c8193053e06dc43681d4836f0a7c6f3886d148a208c43088530fce216c36186610b7a16ec62c843483270a7c1308acd0f1a0754287407985de06dc03780791bce0f8441d8183061e30e44fd81851e3238d203cc2ef08c218440c98bcb046e011c03c894912d238fa0c9c4610c220bbc0cc819301390f8617783e1036f17340db43e190a6218428f882300de0f8443684cf1bce216c4ac87fd13f60d241a585bb139e33bc01883f3076211cc22943e180de0f0423083e10ace21ec3c6446185de06da1f0c06f0c220f844298a1710c10f861778bcb046e011c03c82870bb636220eac1d510750eee1778bcb1b3208da0c8c2ef03222982103c9590fe503e635d8a61099204ec62940a585de03e4052819d162d01be037884082c309a4528412d861e29da07cc2ef177501be40c806f062e201c09680f90bf201bc1878831183a05840188a77182e0f446fd40f980de0c5c41e812d0776201c18e831f06420c3c3f988a714c203e43ee8553040e0f4453b4207906e20a47988839070234041f0820713f233542ca43d18caa194c34c8031170e0a7402f89a2877704b40378317061e186453b880681f30bbc0b68f211d6501be096806f0d8a17e4597406f80de1b12069cb7d0cf101be41e806f0259029653b8ab1033a34ea037cf31105220dc3c787f300de201c63e80d304fa09fc05240d38c5618a431185dd0e421c3c3bc80d308c2178c4d983a1147a14841dd83d081a731cc57580f9014b1f1445b87aa80df186431188390fe60654530829f105218ac31485a909e61a9463e85dd0e2e1c844fc874f0e6a1d2c3bc8d45133a1eac13f89570a42054c1dd8ba701f20fec03780b3014a12c2037c27f0ea21ce42628887113e303406b84b111722fd433d80d317c20f34037495784fe26cc07c895701460b4c2ff8c9f0fb9255e443889f178a22523c7c623107220dc414862904d21e3c403822116fe036c1d885dd038212745d38b068f1f188c41c8837105218ac31486191e62065463e8a610e421d2c4ab86a10f1e0e746264957848e1a8c4ab8db502d6169a597c619162b171c2e28dc502462d02096c12d10752c1e63980f895c3237c42f49dd95de1faa096c12d107a210430e8e76825b20ec0968840836f1aec53084c9032104b641e89dd036e187441488190fba25643f986c3030604b406e88391b5a081c35149dd90823cc40db883d053e07564cd88370fba04c628f8895026207520dbc83d13ba10c40db8840958b361462d813d008a0a6c11b4a6583fe2cc436184e10aa229cc3c48504836f1874177881912b21fcc76e87c503fe19d40c185cd061e327c6be82b514c23b5c0db49dd9082277441e49fb9afa05b24eec61d133620dc40c89590fe6147c1778895025208dc5978b3e825b36140b2812d0aca1864362830f14ca2f64129412d8786123c09644318ace3b620eac9dd0306187421880dd03a9270e45d865b1cd126be3f58aef16a1189e406880f0f7e36a43f64033862200ca312c5cd120616f40518b5903a511660948ee680db00f4027806c86270c4c570439f873e220a191c51d092e0ed431384651366189427e427388ca03fc780845901f500ce15f8a0d04e62bd422b822f135e00cc19144fd936a140c28084bb174103ee07d8ba10a0103ee25d80fa845715e429a853104562f32231c4ff09fa3e6423189b49367178c4e1494383ba1b0c58386610c6626844da84bb09fd23d625b8b1491cb106468e45db89a639120eac1d5118500be2ed802e88b3116426a85008edf21a418b881081f30d9c1b480f301f1) (q (ReplayFast.packedGroup 6 0x12d46ec8ecb0806108455e8829008e0a4c718808107e1063e177823717960e6c4cd8819107618441dd80470f8a38c40408da9147a20e422a8c871cb101fe00086dd00fe020e26384c9184901fe00086010b9a182c36e8cdb0106201c03f8685031e20da0ddc685149a196c670418f8452186441d883d10323dec4ed823b136e2b8c4f18f350c42102c1fc83f70266383c5538741058627e45e986fa814b08841898799055a025c2be40838c021b7417786b714c206ec61c82b906a2027203fc0010c161b7466d883b107a3dec3f9883713b604a403f8c07100d01fe00086dd05de01fc35b8dc7031e298203fc8190002182c41e86010b9a0bbc1dd8bcb046e1f14023808300fe28f422a8a248003210400080a5042a17cc10c84d70d86186464c83d088b318fc64c44399b8a3cf21f0c0fd05860da21eec81d0fde200c766881e844f089c41a42159082085400083d1906a20645b28806842b21040008835042a089e3168a20842b135c1e880a5044e180c2c58a1511f21b0c1878619199a08521e8c84100020dae41a8819177e1fca103c8190c5a081a113c227108100be28f802e844f206441b836b107600043618a0f12aa2544363830f0c32029433488351072201c3f989fb0fba089c1e880ff0f5622dc40b8829060e2bb44a143d183ba1e543c186c30c6614045a584690afe250a1b5c0010487135c41a4227902e393a0fec16513ae2c8c2ae848f12da169a0eac5f90d66238406385c70b8a06e445e8020824f233428e84dd09b61b14351824303b208744a940a58002210441a8a2110822cf409380010dea210410c80a51e06163407d8619144103ee2fc8b14814b206410c884114423dec41b883d0432000442080a50fe618ac3148619102e393c4148e5901f632342f285e30cde15ec4da8fa90a061b04059836a81f718ac314861908ca125c56089c90f8a07f40af88b70aca1eac1d880ff174e03ea052c0011082086431586290c32151c18e8269014a393c4148e59191a27e45cc866f044d0296093884107822c8c5bf89a5028e201c05281d4844f09a4315862908ca125c56089c9191a07f42ee80290e561d3438e8151170908660008834824f0004420809b906a3c7c510407985de1ad2000c0010136049c03c414f843a0afc5a789a6824f053c30587dd106e049c1c08c27034f26c440341278c161f7440c821905921e6c4034079824e0004613886500f23e5457081270002069c6138815104e01e44d741278002069c0938c271c51069e0008c2700f220ec41b880717fe1f7207cc00516d9026e000809b0c16069c0a780f91002217c3f58abf10ad053e30585f30dce309c470814f14ba3cfa07cc001034e182c07c881d0fde207c55f87d881f300040d3809b0c1639bc2d48669184e27dc52580f90fee2aec3fc40f981f229a470d8549048d069e000809b0be618fc2e3814f8dce31c40d38e8681f331f4073cb8b1a2d026e113809b01ce026c11389f71bc6026c11380f91042200c5cd881e81f300041e8814f0c06026c113807901f21664534853d1cf22bbc67240f993ee03e43508c7d14d2245c70d8b8b1cf207043908e2d009e2d7a1e8c09b044e27dc6f1809b044e291407cca69110239e204dc22713ee000404d88271002219440a8c0710ae2d4430589dc81371b9c04d860301f1026e3058a4b01361fdc47587fa8137292c73785470cd2036c5c58d17013620744018bff0fb1026e134854718fa0c7c3508b8b0136345a18fc881100d089e6138000843318fc2f986e7171217dc53086b91a3a11f47c181b78b261d0a0a7c60b1cdd049e30186e701f3162c5ba8a1481d720ec04dc51f106d01e6305800080df09a4400400180f201bc3528001013608640758fb51bbe089c07c89851e7903ae0378079013605f410c8001093e03ac76781b71bce387c0a7857111de1b0c18784d31406389c1d88b7b09261efc02e8b0e81d7026c000806f00f20f1c0be80eb1082379c093814e844f348c30683a71e79049e2b888ef0d8637a406e85230c6e271c501814703b21c243bd83b9024e0fe47514219813601e403782190bf2121a0dbc86510be3e5446f414f9bce3ac2075c86910461dbc735409b80de01e4000809b01d608042cd8e2b167a29a2075c5f9125216342a086531dce0e9c1ff8b56813701bc03c809b000227dc73580e79002219442f8b9b1029026e24f89290b1a0f042b08f23148200b44b480610c1e240c53081111b21000603c806f000217e4073814f1bf6026c6d88c1d0ccd026e4a582f3013a38ca000c3d100f201bc075817d000221041e384f31bce026c113857111de1b0c598830f01ba06dc0a38bda836f271c60d88210ef60c7c384409b9bce21843e7885b0aee36743628147061e06dc587400187a201e403780eb02fa0f1c279884105de08a4120829f1bce000411388ef061e35f404d8908844f207c3e5858514c900066f388610f9e216c2bb86c309be138446f8d8d139e00a438482270ef600021e8c07900de03ac10cc17d078e21040b582411bce20f440c88390ae223bc5988321063e1c243bd8595183505f62c68c4281d705f40758e2301d605f403783c709e6379c1e883dd1bce08642b886c917621fec3de8efd1b1a060c53981ff08720c842a8850481d703ac0be83e11002219442f8c410fd50f86075817d07c2) (ReplayFast.packedGroup 6 0x39343e2883d134e341c4038147147d01fe5508000804b001c0008aa1106e01fc41c856b0702025c40c88350006154c003824100021f7435f883d004a03f425d8bc305a613fc7cc8ee509b226c419a40258002000c3ee80970aa6001c03f8835103220f441b88390ad622e419180a5070204fc35189b1043e02640658023004a136407b88a504562d2c4f989a1057a1bec1b483951525026604c85e308ae0fac1cf40999342227c39b86fb1ce6026463c8935076e0e6460689f9089607641b640a5907a20dc2b5883b159a068203fc07f000f000c04b8001029a001c3f985530fba086c24a8eb71c9e058432883c112c23ef2003c7dd000e1fcc1c089b8800f154c07288190fe620dc7bd87dd0436039441e85470d46148400380a5100d001e3ee883501ca20f432886bf115e043c72c800701fa12ec28140079052396441a883d025a001c26c8aec821f043c2298b22825b20d441e85470b52396441480070bc6115c0fb400784362e344d0871504e62e043878007025a00da003c21b146223f4003852d07ad053600187dd10761fcc7b98836812f000400187dd012e17f44488807043a06ec770413f8702069a04bc097000600043ee8553027e03940a68a4b17660c3c351816d103a1fdc427880b11562f1c4d381e313d105b628e885b0a42147440f87f9101a029615f8311014a29420b0c3810d45053636e854a827f025c52280030fba26e43f940e990761fcc6208838812f000404b800314960004074800a812f1b744e18a4c81130d5c1ff40818ab615741e186ca809b1354224400d8536158a001c0010006003400e8eb719fa393a00ec49500021b745d988e3032e07bc1aa899d08e6138a006c003000200740408eb71c9e20643f9800d118e025c2fc8089027d00360018001003a020440c87f304d2393c75b8495029a058440383110442273402681330526003404680f11a4e0da20b0c14d0002000c00e80811d6e03941778ad9114a0d3c1378cf70062302446283fd0b96197c20b8dc10b420c0a0a6c001003a020400187f31032393c328814d1646201c0a3816081031b74041401d8006000404082ff1d6e393c40c87f3118e025c00e813f900e0c441108133907237843e2401d8006000417f8e4f1d6e231c00e811b90721f146d6811d186d025e2a083a716f213aa00ec2170001002e41d88eb106d000e00080030016025c2fc801c813f0a1402440978002002c5508003013e025c17f883b106a206441c8807107a21c408e82a5076a051c4148ca907261eac70987c516d23554539409f80020bbc3c9837c812f002c03fcc150001002e0008003001617e403f82ff01ca20d440c87f3107a21c441c8269011208044038e0702c224740a0859b16823964414839b079e153c1da408985de2bc203fc6510112171c0928ce70871002e0058003107620643f9826900fe20e446f88391032000417f88350442201c177818f107a21c46d482a50f8a09140a08f531796079c3d5407f80021fcc40c82ff106a151c03f88071c0e29441f081470d9e20f41108af50d460294160809f012e025455382a71ad2174c2b4409f896216e4158407f80020bbc4df807f18b61abc0628f3d084a3b2a005c003000212d44e882ff103208a441d8835107a1fcc25d84b704d2027c43888390c3636a479a83b50f8a002c38a88290e5a231c3d580ff0085027e00082ff10321fcc1348835096e12d44e8883d0a8e01fc4038e0714a2088457a82690d46029415e82c118e61aec55387490b9a0ac40c485b7027d01fe1778c9f1206183462d813d158a30c402282610535000e41b811b013e05b403f8001000603941148835107a20647bd88071f3229242488059003a20e464a83eb0d6217fc09480a31e42385c3d58e1313ce23d41608ba0823701fc000800301ca3dec04f816d100e20d425b883d096a309440c82290922016400e88390702325435885ff0d4604a411b8f2104ba1eac15081a8813f20dc08d807f0002000c09980e5106a20f440c8f7b0fe6201c134831104422aec41c81611f3219440a38b1d076225745918d3b105206141ea8ba71536027a099c11b00fe0004001881901ca20d47bd87f3100e12dc134831104422aec41c81610ca2051c58e83b112ba2c8c69d8e59105206141e782ab05620e5c1608aa6823720dc3f9807f106a000400180e5107a3dec0c38f99103209a41778ad9114a08a41a7826f0db20c3c0a6883902362264231826509b227e43a081330bc6221c27e8671172d04ce0998c3c829b0bbc56c88a5069e09bc67b8031029a17fc5784187896a327c2e682ef00063acc612807f106a000425b84bb01ca3dec40c8269107a2b64452822904de33dc36c8031061e10b40a68839187a046c44c82651c1d05361778be502422e44604400380fe0004040816d154220dc1148059107620d441e88191ef6201c31089b71f2e147c4758225030e0aa41fa83f90dfa000c441877309b203dc0a683a2830f12ec0c3861b137905b600082ef069a1e4c0b640818002020436d80790332202c40e87f704421a8c52281610c8e28bc0a3848b1b9906660408215107501e630482ef00f224ec6ec80bb0331085628f87f3063e063e6788000810320dc03f883d0af220ec41a87f30a3e276c4db8f9702520c7c1cd8819133620d400082ef179608dc0c78c9f00f2))) (q (q (ReplayFast.packedGroup 6 0x2f9a070c9db101d033600b8033000e03a406680e1108503a600b80010b660be479085ff1d66048c09d85c90836398a06fc1211951033600b8001006616cc17c8007015e033406f80e180020a0c64882b718c1037e0008007108a2b744778325061e051c63040cd850603346b080e102ce06f2066c12309f5031e0fe83ad1abd02be00b8033000204dc2d9409580020cdc5cf4033806620da049c2790f6500ce003809b002e00cc6ef800105d23082040c7ab04f21f72019c007002e000441a803318ba05ac1208093018e020441c409398ba2cf4361408196ee15e428e88ef119a18dc1958594802f005c0038065813220d200bc83d002e0194003884316222882032c0170102000403280930e4d005e41b8081002e025473740178102025400b87f2812b000467987270bfe048c5ce8d591631005e0408033053e018c59887c50fba11ec2bc800106be1a9410d8d39025e28c44fc8c05015e1d7c17081ab110e005c0ba867b15fe0f343854081800e037c04a80df000e02043fe88491266204205fc8430fee24cc40540818fe602fc00380df14ce026440480cd196e223c0a386191646169c04040df907a037c00380e910a20e0c42140e981d2037c000883b030618741878409118503a641e806501bf3bd4003824281af216c28e8434819b1fd44048afb1089032655d885a818f00041af880b10221f5c4068623024d02fe0008007106a019c04ccded11f1025e3da849b109102564c884d71df6202203dce6d0f890196000807b106d00ce0338000800f00043b58006803b218442d881115e61f9a003c00103e600cc42b88650a3e001c00086eb003a01943f54033806620da00ec01d000100ce003883d012a15e40194095800216cc049c12913b620ea003c007108101fe6038814800f001c41b407b90761f740338d96800f01ec2bc8033000e01ec41d8ded030501ee42987fd10c201ec3f3821b11d6214a03dc51f000e2204408400780021bac003894680cb21a400089b1130220543e982891f5d00ce41d8acd00661f72029c5cd0a5e2abc35c40338a3e26c4098401d838a16ca003c4c90321000e3b580018066001c000801d142627440638003012500ce0038001003a284c4e880c70db600cc24a8a61038609d434088ca803b014c0198495000e000400e85fd0bf23adc727805d004a0c341de8125024217246058b40803b00040298033003a3adc7278c1500ba2a044ea401d80a600740194053800600cc00380010fba01ec52580651032393c3f9880706220afc03f805302660654602407f9c9e3adc24a80e90782163449485610cb632ec3d3827a80cb01ec003800300021b747458a5d00ca01ec03f80010dba2ecc13a80c9197d01fe001800700021b7404b407b800600cc24a800700021f7403f8eb71c9e01ec07485f90cb2245464c8c33183a2bc4452841711760ffc17882f300b638cc20c81810096124c06f8a63075501ee0008033092a001c1e083530b1a24a42b089030cb632ec179807a80ff001c00086dd06fd00de2de85af0b8100ce01b807f0065024e2668cf114b900ce000803701ca00cc00180e90fb901362ba8828806f206400187dd0aa600dc27980930066001c41e804d00ee17e404a822f045a00ec0948b411dce026434483e707ca166c3e28e1303fe0dbc078805d010d02660038b410bf200041a6894b11ca30ca04ac00100061f7415e82bf100e0d344a5404d806621c441e8839000600043ee8553006e024c00387f3112620ec2fc8095045e08b450681291dce02645a08525009a1eac34e80bf0622196440340bf8fe61a7448a830f0db2186445283b500b620a41ed83e50049026604986a2812b000c3ee82bf100e001c00080330126224c41d85f9057a2bc2049c0370066000400187dd043a086c3508007107220f443887f3100e025441d85f90125025600080030fba086c3f9821d100e0d3435080070c363cd415282a3076a051c31288291956096c02e8487053900de40c80371069024e32c8c1d0d2600c430c89ff17d900de01b800100061f7436e800706fe17f4403821d006601de5008838806f00dc41a40658bf2075460186570372288a01bc00700021b7474582bd06fe000c52587dd0aa61fcc403822f06220ab44dd80371352024c03280948067001c000844d006501b626c80cd09fd0156398888300aa233a019c001182a206404c883500061f742a980070fe6086c029883b0066028c07e84bb05a6240c281822d1cb204a403b4053800e0004328892901f500ce3ee883d106a1fcc10d855315ea20642a3803300460c6c4d68f0f048e07fc029857c8067086c019806d0b0a160c3e28261105101b610d86a300da135422b845d0c3e14043398a730cf212bc1b2822c80db086c351806d017e12b427f83f50b6a16c42548674817f1e5c46c867b0b5619e2036c21b00da035c05f82d11dd208b206bcac31e022a6c27c40bf910627e45388d1b0e7207a4281867b01ae0d94117406d896e13d46b7404d81fe01b478087010dfa1c84026845d0a01026600380010dba3a2c04c89d10c061a4204cc0010dba001c1bf8003012f3a2c52e81bb0192284448181c7017e33b204ac2ad012a0aac1b483670206072c39d871b0df62bd40a740259f7a23442494007812e000400187dd0aa6001c0128eb710320944550805d106e) (ReplayFast.packedGroup 6 0x2642a987dd107e2f74052c067014903a67238eb68133000400188350fba20dc41f809901d22104075c0e51d7503a60008eb7107e20d40748839011e25d456d8807194a241c69c8c7f0fe62f7c40c40e9800220fc41a8ae518ea20ea04cc001107e000c41a88370fba0f1c334807901ca210404c80d5897229aa04cc001107e1f7456d8c4912ea227c3ab87150e961c3c4d0808f100e0d7c03387c51c9a16040e78b1b040a00240b78caf170214d444b83970436054c652890709ba276204ac9eb116e004a001c0030fba20dc1c08095013220e43ee80d5133a000441f856b011e25d4403863715ae241c69c87f317be31f440c40e18aa6019c5ee40d5800219a427987dd107e20e4414856b0c6e25d45d48ad70ad61a8c10f801913421e1c37d846b073a0ecc1e740958fba000c1c088371072025404cc84101ca01e204ac56b0c6e000441f856b0a1635dc41d897517522b5c4d0890710ce138440c86c70dda014c06a8afc80a7127c23f8e7f0a361424677401d96721b1a001c0030fba235407280950fba235400e808f101500763ee86e111aa039460f8a4b011e0262001c001107e21043ee8003106e014c03c808f12ea201c07087c51c9a16045d588f1039e268425080bf003a004c3f98ef31a7223f4602881913f200ec15e86ed022a10b40438e531b010386000883f0592019c064c7f31de62062001c5531cde000c5ee40bf92921644054c8c11c79014e000805311aa1f7441f80a5811e201a04cc8eb101d02560008f3b1362204a029c00100a639bc3ee883710821eac41f87f3043601e457288290afe023c7798975007e201c40c80670f8a39345d58caf17d2225a03cc001107e175c41b80eb17061f147a48b8f05aa201c033881880a7000466987dd106e20fc414857f1aee023c41d8807003b18fc16485f7028a0594756400785ce0292001c6ed04260a24066864c80030004001801c8003000400e860b000d00060038001003a07cc029883680ef2c64018810d0715014e029801d1076309c12080c880a7007403b800100f2045402980990f79014e00e800100f2045403b805301321fda029c01d184e00740008079022a01dc02980990ff5014e00e800100f2045403b805304ba02547374053803a147c2c08001022a1bac054812f0a6a14cc3f988070516087417d80528153000408a80770faa0266145809585f6303c30b407980ee1f1441d801d184e01e43d087af17fe1e9203cc01d184e20dc03b807b0cd201e41e387dd0b0200bc28f812f0a6a14cc40385d9043a26ac57a87710e2901e603b807b0fba1604017851f00020d7c09780790a6a20a44d583a1021d01fe7298cee80f31604017851f00020d7c352812f0a6a20a42998a2b0efe0e841ce81cd040a08c466c8758803b001c0708001000e00745d68001012a007400380790e3e026442b880100fe219204cc7f3017e02644238c071011027675b81091c9d01e600086e900f100763ee801d01c2210441a8001003a1ba40548603013a01dc07440bf817e215a054c01d01c20004374809500ee2d5405485f3156a201a054c83b1cde01dc000835f0d4a1f7441b87c50fe603ac10d8e4d07da2e0a04ac007012a0004141800118a232cc180819e812b000400386e9012a180c07b809d956a000204ac001000e1ba403b8aa101f603f417483370eba02545ef8a9102460e345558d671b720274054811f0b9a1a3c4b28127044e1faa093c2271d4903f60038aa100ee3b440038aa1108203ec12080fd1086211c74f88ea821f167c002875b163503f603b800106be1e7426b880b0f7e203c28f86c3170618d431985ad11f2254c06a84b281f7001c0008a5b000e03de55080771da2210470e80e98f3a201a03bc00701d201dc2cc8603149d03a61c2800081c313c40004077800201dc3ee8067027d024e04987e4819b04341a0838e80ef098400380770b260004109808300ce20dc41d80c9949623aa052cb190719020e14488b70022264a03bc0010dd218fc2f98c3a800f000403b801d05f2001c649876b038a132436f80830a0e14342728275197e11145998c5280ef007400080070dbe324c2b684cd018a0be407b8c5b03e1007600080070dbe007450584ed09de12344af401d8002001c36f80f7003a038400b401d8002001c36f80f7003a1dac06680e1014a1e2c5258076814b000400386df003a1dac06682fd122a0d1417280f701c201da00ec007000203245f580fb0002001c36f80e101923e9c07487dd003a02947a340fb8002001c61a80c881d3000400380c917d603360008a0b0dbe0d0c3698451019a03a4764866304b2082419f8f0d14a503a661a800081931f7407488530ffa086c07080c881d3038400380e901f62914000850d067a382a07dc1f3000103a600380e901f61f74052c839159a029408e89ca81f7000436f80f7998a330448a8ec081d31f7442187f5157e2112070c007019b24ac0004007800e2102057cbdf1011026e1448337150d00ce6b08698802f046c3f94007802e001c04d4017802e00cc26b86c30c3203ec55c8b3c8067001c41a4017907a033400b800100660a0c2d982f9000e02bc070885103060c3c650825303c206f2070c001000e005c01985b302520334091809501d239940708121075d03a600b8033000202bc14181650ae60eb463085a71d1a)) (q (ReplayFast.packedGroup 6 0x162c05f84a10216016c6c288c9002604840438ce9009603140f0851480d701ac001402b80d200543ee800300d6139c086802b0dda162c4b281e9163224f405d80ff0802356c14c8077057a0b9c68f847d083e01fc303842a80ff1ab40a9406b8b1602a200ac8410fba20e4035807f03de01a40a984f301de032400a8d7901e103be07780c881e3017c1a5825481df017c1a5891280d721043ee883900d603bc03f806902a60774279866902ee2c044ce87c5002a206441482d518b231f41e982c711060ecc37e406b907203bc03f806902a613cc00185290cd203c44ce8b010f56206441481cd04e20b544458c590aea12f44fc810f0eda1e0c63181b108d608d403583a481e322dc06440ef8fba01a424f80030b2e11fc03f81ef01de20e4078829d001e0fbc1de8031060a21f440c40f182a611fc2cb849f10322b5c4cc888b18b2219c25a84bd0b9a0fa44d0883b190a34f40788cef0a2503be41c800300d201fc07781ef030e04ec080857700ba25a4018834904b6051c0f68a7b034d061e001806900fe03bc0bbc06309e6005640c87c505aa1ab425e8c5918fa005408740ef8b2e11fc0bb8a83077a00c4077818702a2207c71a8b42830f03240e2818681df17c469e407f90821f7403f81ef00d207e419d84e70176054c001893d021a1bb41af829f0a5219a456b883903e616a42f8820101de277a100c99d10521f143d585750d5a1aa416d85ef0826103c58440ef8d16326205dc4e7021a1bb4250805b1cbe1454077847d0176063a0fcc1ef1072000c100891f0be2326203fc069000607bc003c1fd0b2e1bb40fc8203000e003c551807f1a3e0de476a400783f2127c2cb847f0dda0fbc7aa83bd031e00c4106800680ff1bb4742811500fd080e0fc849f0dda1c0c10988a9031e044c7bb800684030d7c14f806703e500b601684e700be0f120fec6ed021a11fc0fdc4e71d4d04b62918e39025907e624f847f0dda2f44288811319de181c1068a1883e71f1451c883a83bb15dc2ba87c280d320d403480030cd2054c2a384b903ba07cc4cc87dc83ef0fa462389a083e7065c42041dd9c9e34341a941978972135c36181dd0cfe2c4c4ca8713148d03fe1198123161501a64208069000614a433480fe820307140cb40ff81fe20d2034c84103e62d541af86690fba054c41a8839100e1f142bb8adb194a07dc0fc87f31c96193c69c8423191e27e44d08e5b0e7613040b986a9190601a408041f986be09040f341f7906a32943e2857702a60d7c75b849b092e2f7c3f98e4b0c9e34e421189f91cb632720f9c841106a19a400181f10a5203fe3ee8153107220640e68d9515b6329416a85df18b231fc26089f90bde1ca463181b101fe32c20f8c06703df1f740f4c807011e054a0f3c4d70972249c47c418791ba061a0f1ca85097201b42ce41e18d0e144a0dcc337056506de662834f117623440dc40e78c7e2e242e280e7113a06da000c00112b5075600089d2839f000414640b9800202e2048c001012107360008a6a8397000433541c780023bfa0e2c0011e59070e0008d6a837b00045dc41bb80023d720dcc001178106be0008f56835700047ad41a9800212020d3c0011b4106860008612833f0004754419980023af20cbc001182506560008c2a832300046de418f800213420c4c0010de1061e000886283030004377417580021bca0b7c0010ffd05b6000882482cf00043f4416580021bda0b0c0010f6d054e000883e82a3000442e414f8002212a0a6c00110d505160008308827f000442a413b80021f42099c001102504c62f68614819f033c4a6412f915e2c7a04cc71516e607643bc8098825b1b0c63586a88083135c02040d1892e0022014c56b19122ea428e8e9d005203441908c6d0dfe0fca014c56b0a3a18dc6448adf00520b643ad82030d5904ae0938129859e2fc2093c8db0ad6147431b8ba9120e2acc5f7411f8dda247c34a869708ee1af2087c86717e6268207ec0d9066503ee21b867881ef179c62340e78d2a22742e24041950a12e42e689e0802b005409581f914ae08d41b7821f02061c9402040db98fa2ebc3468794806b28142f086ab016611ec2bc8b31097a036c44f80e118fa00d206dca05097a11ec2f08579035e06ac62288950cea1a8429080db006a1c843a78b210e960fec6da824704961b0455240078226001a070c89f05be1d241108cb71716054206ac32701b6039a052c49d000a0292069ca050bc21aac0598b310c962a5425e80d305be26843c48c7d13f1034e2bc81af03f614dc33d8cfb079a119a052c89f0e2a1cf43968d53008500d644185dd12422cb2001c001000600d441a883f09723d7204ccbc9183500d600080030fba20dc41f883d111a178440c803507022e0c05287c4806b000441f88370fba000c41e888d1ef6151c01a827704c6023c69f4035800220fc3ee888d103217840478d7712ea1aac403883b05ba019c29387c51c9a21045d58b83039e227c4d086a10a422e0459888830efa28c41fd803509c212ca03cc02716e6034a001c0010fba20fc047880701c200043ee883f106e000c41a80991052393c33480790b52039442080d5000220fc3ee897515b6312444f87910eae1c5404788070afe0d7c03387c51c9a2c6c0e78be9000a2cdc66c863b0cfe08b43538888815f02bc3d640998002) (ReplayFast.packedGroup 6 0x1e2000c01510820064013825d1cde300445b8c5d10f237cc0498acd011e00041f18df90fce13045c986d10305009e0b58019002a21041af8003041e00e43ef87e70faa2a645c9847b13f21d5457c87d704c21f6c2328583004e18645948d0d193100e64208039000603145d2806d043611ec69c80790f5a00fc0284079974a2b6c07d406d811e0064107835f0fea1e8c24d81e6807300e4420404b9ee2212201cc01904c2000c107835f00722e94025858310561fc45c98adb153225f4077404b974a0984031816b0096015669c897d140e014659880f71141012e3fa87f108ca29d445a89408073006413080150a8e0d7c4248833092e065a00cc1530fba006401c8bdd0032026c7374039803239bc5ee88b703a9009e0d6818d0cf100663ee8019018a009c01c87f9009629e442f821b01ee2cc44e08ba508f634e445040278032012c53c8039053e0314279835f0ae203dc5d28ad700ce01443e9846f1002052c44f821b048e1d943bb80d906661d9c0138ac316ba155c0688c1a80a32b5c5d280f70c462cc436184e100a2193c45040518f7a227c3b28050807320e40258bdf0032000c01c8241053e14a406284f306be2e9404d8ad701ee210431188ef16021b0c270895303b2122429289a10e46014405d879e80971f7406280190096023c5d2880d0f7e2b5c07b889f00aa292c3f68627029637843418c8f102a03645808b2480ab15c407b89a10e36227c3b284f306be00541208051102a1b94274834309ca1b5c0eb86190ba20a940e98f1880a315c431188ef0d8613841988c6f029201e45ae83cb0aad012e062801902d601440258a4b06be00542b880f71382023c5d287ed00aa205434181d70c62174430d8af680ab15c4311847b015101460628019009605ac1af80150ae203dc0478ba515ae020440a86e509d20d0c27286d703ae18646ab853b054900e627480908033054c02a801506be025c67181f100321f7c42288491ea21fd43e38cff0f5a086c04784231bc227041258051009e1d9c4f785250e021c542f386a9081a34aa00cc7dd10720d7c02a809703e2026425c80c519c603dc35486ad0bd2174416e82cb01923e6400c8715113e1e043f9821b121e01b401c8700819315c41af849b019102660628ce310822d5407f80990ae2188c4f888ef0436137426d832d1382220c5d28b03113d02ee2cf87150e8e04d46578700815718c459381e2812f025c3ee8343106a12e435682bd0156252c05c40ab89721ab41658806812f0054420809716562f8a04bc0ab012e2d5402a8015108209041af80bb15ba21147a887c70f5a1b0c47780dd174a2cc456b895316e607644868078817702ac04b8b55108209041af8839013315c431188ef0d86137426d8ba515b62c0c04c8952812f01545aa8015108209041af8849012e079a055c841017602ac0408844815702ec120805506be289c3d8849b015502ee1208055002a0d7c42480970157023c0f3405582a607c4031801506be02ec53f80ab0d7e1f7402a884510923d443fa87c719fe03dc211821b1bc2023c4e0890f0b3e006412587690ef603643b383330aae009c5618b5d077203461e5867880ab0d7c03181f1017602ac3ee84b9018a015404786a90d5a20342e685d1057a2bc442c405583e202ec53f835f00c602ac3ee84b9018a15c435682cb05ba1aa42f485d101ee03247cc8019113e1e043f9821b121e01b402a403987f600e444140c98d7e125c3f9821b0b3e1c543b4870f00121f140a58de116ba03f412540c5802a20f2055ca7f002a2d5442080ab0fbe2b7442288491ea21fd43e38cff0d8623bc10d8423065a27042ab80f7087502ae00a80c5165621dc3f187d50fce1eec36188ef0296137426d832d0e42220c3bc8b5b1606032460d889f08ca130c05586ac818b29fc06280d101ff1fe43e5821b08f627042118a9901f72e4c077c499114103462b8862311de1b0c26e84db15b62e9458180c901322cda064c4db09ba188c24b84f718de22d4390895302961de460d40c594fe005442d87fd0f9e15dc10d814b1bc2108c4e0832f065a37d43908b4d1106396c387889f02e6034412440bb9efa2f7c00a884103e238847698b4711dd0156441805507f600e61858039096102a644f8ac901f50206477830f151101065ee87dc802b00542a98041002a1b8c7374041802a097402085531cde020403fcaa30129010600a8553000601fc03d8599042602a43f581670fbe3ad402040a9802a154c03f807b0426000c2cc82790f721eb40b08eb70081021e0ab817a80ff00542a98e6f17be01fc45b8ed080ff005473788b717b900ae22f8a8d15bd005600a802b0dc228dc0f7406b88fe045c0fd80e31a1100ae01581530fba20646bd883480d3181c29f80208097023c406402b89e200560018069002a00ac035804b010e01fc14e858b01e21f7403b8841017618642ae8147024a02a42e686071e2a0af4355816d02de070c5c240bb8d8a03240e240a98b1604940908545075206a478a4087800601a400a802b00d6012c2c5807700fe0044043829702fd021e1a5844e80ff000c0348015005601ac025858b108201fc14e8087148217346ea8152810f33a430c8a6900be095a03fc84100fe18645348cc70d8901fe2ae8931028e27dc52582470fe501de23f849f078209846a6404b89ce)))) (q (q (q (ReplayFast.packedGroup 6 0x227c63d40d1804a006c34180d7003601e406080d100021fcc41d811b01ea2aa206bc01b00f2009406080d101ad037608a86e509ca12845998eeb0905035e40887fd04421a0c70a40c180f2030440c8807106e35fc41e40c1804a006c34180fd003601e4012886d0182035c1af80dd01f62dc407b8acd07c60b3c3f987ab113e20e4414811d174503f6012801b0d060abc49b40fb80f2009400d80c101ae1b9424f8683159a0a5425a8971107220ec22a88b281af01e406b885281bb01e443680f7101a202c608851d140a1aac25f80ac818300043728283068616fc4bf8dc3071100960a980fd106a000403c80250182037400088e701ea0302012c0c1004a01e400d8eb7110a20d400083c70972239c15e81b31946201c22f80d1107a2be42f38775113e20e42b88f990cda392c60d40d180020a0c02440bd910a02f4068402582a6000403c80fb0182009406ec5a51db1009603c80ff02ca030407d801b068e173406e869f0972295400084a316ce229402d813d1e7a00941ed853c81ff030407d807901fe1694080410b8a06136454f410180020a4461640ff8002030400d80dd00e903ee07e80c1106a000447380f5857a328a060c079110a0304068cacb1091030603c80bd897206ea055c0f5035d01e60a9800101a202ac218801b017a01e403580fe80f30004055856701a2030403c814101f502ae00d80bd015603fc03580e5100e20e43d58c231032241416284bf012e20ec4148b6107d22c9c4fc40ff817a03f607a880681f7232c59a8c651ce102ae05580c1017a034407d8eb9100d03ee2cc8d828157006c05586e111c502ae06080bd01a2006c0e780dd015503d640c88b1106903be6c3800081bb344400040c1800202f4068801b0b2e231c06e84a508fe1b84272897112f60794060818e81bb000406888c70b2e02f400086cd0d3e12e440380d9920a2062047c001011e01d2055c01b01ca201c727883b0fe620d4414822108be02aa035c4e50dc201aa068c01b01ca02f4066c5d70193308c40340c58bae1aa425c881b16a6202205ec4f1003502ee0008213051e0454667872f15a902be2eb8884815b000c40580a99d3a0b7a00dc01b02a5026e2cb8b048037006c42040819bc2258c64586a10446155431c8c7d08d9006e41c801b10320204403409992d22492040c317010231544828b01007e0ca462784151141025e18a8c4a8037054c00d8840812b000408a829109420232047c0010506165c3e6407d80fa1f3a03cc1dd105e16243e5401b900e023c00d805f167a223a02fc64b0ff9006e0008079100e023c00d8283196a007e0008d350129006e0c08097061e006c1938dff09ae1fd200dc0010506006c0a1801f18c22ba447b805f14b204640a08c28812f1b1447c8adc811f0004403807911d2023c03f88391bda2472049c06303821fca03fc001050601fc65a408f800223a41af8093013a023a049c22700020a0c44285cd196a00041418d7d18ce037c3218371046d006e000828300360bdc05e8edd1c01024611b8000811f01043fa8cff196d0106001804081030c5c636407b800222b43768283019a17342eb891f0d3501e60a98841106e201c095883880db142c2b7810e80af04ac40e40558006215c4218911008312e40e4402b903e20744018827103600562b588db0055000e11480018fba054c00080c5000601044458d750b9a21040f788ff10750006062804105aa00042a986ad097e2e9472e878900a1000e0a988390fba010416a8001002a21bc0018529018a15c407b86ad097e1fcc5d2888b13fa097c10d804b12f2243c5da814b1f65007630d85d11e3218c40c5401582a620e4062801d0fba010416a80010aa6000c00a857101ee1ab425c81ef106a2e94445834d017213942e6804b0db222945f6805f028e155c1d88025093e3484520401d803a2102025ceed131202b444f401d82a61f740628839174a01044cc888b082a0072020c001103100763c4810e8033211c2e888488003007400085070031007600e8152807f0cac5f7401d803a39bc0208019041e000a00ec7dd018a00744208ba515ae1fcc23d8d3900a100e62508038807b09846c240399292163449483c10a820d4c6af8f1d074e06840c78d90803b1f7400c8001000600e4062820f048213cc1af87ab10821f140be80f7133a20a40028ba515ae1c5438387330e7e354c3828071007a015c270801c8073083c0be86168003054c41a8015003200043ee808f09721ab415e8807067a226c41e8ad11076194409740278b1a24a41e084a3131e196c48a8fa2800300045aa80271cde2f74748807a804f1f740138001002a210401c8b9500aa00fc41a804b08f634e403c404b97262e943d187bd00961fc201fc02700721ea401f4055906a009c01c87a9048200045aa884106be079a025c46503ea01e426e80f4807f006400a88410a8e0d7c0cb88488073009c00c800300022d5400a81811082163449483c10c32158436281ed061e05f414c812509562a4415d8806804f00045aa884100c60064001801506be009c01c8b95007e2e9402a87f50f7a1fc42328a75128207d406e8078807f005442487fd00961f3c56d821b08462a645c58b37098209245898b4c807324a430c8a96804f018c00a801906be2f7c0578e210f7e16140be88051bd6119432081f509ba) (ReplayFast.packedGroup 6 0x4019800f003200445148a1a802301dc0084085808220d2019c00f0032097401986491f3d00b65148000803f04ec1408160801f003c00f8085005902360b6826902dd021600080191a6221d4037c5991e6500b600c892307b900ae0378826803f003c00c825d003e00ac0168a1a80af09f43e2402d8002037c0f58d7d00ba12846eb823719de0d640718ec3092601140c8802d07be063c1ec402b801e0064015801904ba03bc00c800f116e01ec03c80570f5501fe3d7827f1039015e13f8057100501ee6c9882680f31ec413f881e803f003c00c801f00f205b413e813a80f3003c00f80010032286c12e80df087e267a00fc01f0032003c015c16d04fe22dc0b0401f801e006412e80ef003222dc015827f0f55003e0078019003e0584140813b04ba01e200fc001001e04cc0a88019003e05bc135813b11d23b3409f401f803e0004007814d192e053a00ac7c905021eba007c001002a1bb400c825d010a003c5338f9b0212128408a801300cb023402d8711041a0e441c78d33061e10a4203400f8002021400a86ed00320974456801f011e01fc00785a300ca17340e5807b0d2a08343218022801f000400f800f093e07f47468d9b1306127c3768e7f127e33bc6b08b48811f1f4c14087b8810b005400c825d010a023c049c7f304da1eaa047c001094204546678ad5011e03b41ae8d3308fa358c203408f80022ef456a4085802a006412e801f00f31d1400040658d5212fc4038837024e20e201fc7c704d61fd200ac01500ca210200ac01506be006401f843f010a01e402a40858002006412e808381be267a02ac7c705021eb201fc001002a201c1af88e9116e0154094803f00f30104420403f908a049c426402380023c4c4794015802a02740004015900e393c0748015011e3ada00ac019007e008c00a8910807f0a0424d87c6802b1ec43dc80150f59008e0008e4f1afa017463380851236210200dc02303b62434081401180020a1445b801102f100660a98019007e006c049808301921734223809680e300042e685d4804b3b64000401980020064279808306be00fc012801b0126149c37280970d561aa415e80b3097a328c41d883d1052201c3e28b9500f22dc438389a1113e1fcc39f8221020a029c03887ab0522045475f40a781ba2672038c005174601c45b6861f158d025e556883c8033020c00d803f012622142e6844700322b4c41e4093810601d203cc0010dca01e2044c8290b121f12041c0010036009401f805f8b163b6201fc05f007e033202fc05f007e034400d407985060d0c65c82f51539017e03a803f019a00fc1af802500f20c1c02f8295010612e404487aa8107004c2eb888513d6024c42040798002084c00d8593051e00fc2eb8025010601e435582bd052a025c253890080f3000400d8593051e05ac1af803f0bae00942a3805f0d560af416782cd00f2025e3768ad51d362c34008810d1b9e057203cc0030bae1aac35481990fe62104480882912e60e84070405f8bae0a5435580b3101e202c28f8411015900fe03c801b0ca200fc02f8dd3182a3b1405380c880f301d401fc0e51082017c4038c230cd216a400d854701b200fc40c86a71cee0c5c4a88367087a07444ca405f804a017c00d80ab0b4e01e43288527012e157203cc01b00be02f403c8806817b000414180c68157006c02f8c5d100e01e429380bc80f316a403c864b108101e600d854710d201e4408405f89e219a42d4805f000203142fa8d330e32006c278866906be0a0c05586ed022608444e283410d1e132a062c66909e203142d4805f8036151c420880700be1fca062c001003618fc14185c5075a3cac66540898006009425f84bd10522104403883701121f12055c0250036151c727809f9082065c41a408991b6029203cc7fd00bf088406a40258036009404f805f00f2022440c883b100e349441e40898b1a19441bd8ce70ab604941df853880bf017c0448025013e0f8c0de80ab1031017e04f808900be006c08380c48113017c04f80250112006a055cf61100d029e2e68c110d4e17842e38e0d0ffa061411082aa811319441e08c1513162c8c4858165024a13942e38a8f083a022202fc01b014e009402f40a7804a027c0c98025013e006c0d180aa813f027c00d80790b1a0f0449485610ab21734053409f803601e41e0809f01a3175c053c5071109027e2938651163a025e4428125128901e60128075908201d4403405f8782210400d880716fe017a03ac64b1079009603a801b00f2029c012829b013e025c00085911859025e2eb8c23012d009600d80bf004903067838000814f01d405385cd0191029e000807500363db4066809f95ca006a03bc00102be0a144c640758002006c012807900ea164403b40978002203c3df880b0b0231da03cccd30035009600d859107822b9405789290ac215642e688848037054c000802500f2034407d801b107a03dc06088191072201c41487ab014e31545b78905058a027c02584bf0626025c3e28a731342116c4fc40f5800222dc2d286cc804b0094250801b09ca01e4068883d014e03d445b87c481f7000400d807901a220f40608025093e03ec04f80a7814e206207dc025003613943e280f581a203d407b8025103220e44038c55058a07fc4828b7100960dbc25a8fbb14e503d603c883c81af)) (q (ReplayFast.packedGroup 6 0x3c010805d0092017c3c68819107a00ac41b87c5147a29b42198acf0c320f1c45785a71c79017e02f80490d560af403b809080bb008400f84f300260024436804900ce21d4354881900ba20f441b8381107207fc51e85311c9610bc0b983cd159d019e024816b0d520176004886d097a12fc41e883707022254028ce9d0155011663e82d9008901260048518808b11ec0284021803e1284004800f00ce025c573805d01a203c41a6892519de124c1e1819e803f0024009800f02ca007c022802110810116496834f1176197448a86d48043004c1b5802d003f004c0048165001e008400f8045108206dc00b4045808a007e010801f0012003c033804915ce0364420830f0b4a22fc735407180aa23ba022c0130012118440c4021803e002400780c90272031c15e86ab0d5a173441e85430ba2371461989ec803f004c0048165001e007c0db80ae803f067c004c1530012003c46a801f004201c44424021803e011400c80208007000c0694035800600d2006c00301490006006800081bb3cf400040d98d9a000206aca09000103460f58000819b253c00040c99ea60002063c8c700010316681800081872e7400040c18886000205fcc5b000102f61bb8000817723ec00040438006010a056c665000102ae0018e0e81533ccc00040a79e12000204ec00305bd026e6e48000813329bc00040979952000204acc2f0001024e4768000811f287c000408d85060002045c23d0001021e11f8000810b08e4000408385d60002040c2ed000101fe171800080ef04dc0004075851e0002037c2850001019e143800080bf0a4c00040218012003c00f843f0026039405c80450d521ab42e681b3004220643e288350fe636b441d82d90ec2227c41c8d8d13de18bc28b40218002007c04d8e4e803f003c00488d502a6007c004c84100020084004843100020084004805f004200240228067002621d440c87c510521fcc41c80550101019e000800f00120a1c5ea860501be32a457380f11c5e04941878d591bb501564188818808b01bc00040218012003c000859701823c2c6178021008a316a00cc7c50aee20e2004c1531082004c02a8009060e01d443a801909e6003c03b86ad0d520a542e681b308b220dc0098819107231f403340778026018c25f8819097a20dc3f98bfb18fa1c1c4d0831d12aa1cfc3628103041501d602a884100ea0004143808280eb00040098a2900d5002600c805500ea21041e38669017e0004009887500c6345403586a90bae16a4004881d0f92213c3fb8bb718fa193c580831d170a25dc1264009802621d435681b300c6206463e82d902622b7c3868e350f96345c0048b6d0d8901d600c800f00db00041438ca915ce0174078809880d7206425e87c5106e01b441c405b8f8a160441b40198026003c0ba805b110a17342eb80191081016e420805b00260daa033c2d915bd016e21f8001050e003c45f829480ab054c42088b702d619a40098dbf103220dc5fd80551f020a5441d84bf01b607da02ac837005220e200cc0e7105a393c40c8837105220d41c0883917f631246808c7f1912241c744892e8027000400783c9001e004c00880550032054a02ac00105220b8c47d833d173a048c0ef823f070e01146f240198002004c008800f003206d441e802b80061f1442088370056034a00cc00100260044007835f030200640848003001e0a7c3e28837105220d40dd883d0b0e178462484c305be1aaa00cc00105220b8c19b838903be06e2009c1530002003c008844105220b8c00c801300aa016c08a86ed1ca60e2c19d871080b70d7c02cc08510810156000800f05c6393c08a86ed012a394c02d871080330004007801108820b8c1af8109066e0dcc0da8d151296000c007829f0bae0a5452286ab1202104405980a88023019c007c00100320974008800f143634c402a8bd71dba030c0a281bf010d015603580190022003c03f8055107a178402c406b801e004400c816d04fe058202cc0110191015e75b806b1339003e00780190022016412e8057009221d202cc0590002004403a805680b300446df801880af006400880570022006445b808d00ee006445b8011011a015600780e50022033200fc0e5015d005604588388023006412e800f00b2023c53380490002003c02c8019011e299c1a1801f04ba004437284e912fe072c43f4011803201640478015001e007c02a84b901d62814008408f80b20064047802a80b3006402c809302a6000404b8155001e0374000843f02aa393c04b806306be221441e85e70bd2201c35682cf106a3964085835a812f000400780e5017623a4057815280b3000400c825d011e315c000800f1a5a023c1ba886d1972051c1a1815b122a008c6a58059027e05440e38c7880b3000c000800f02b60d0c01189151a9601640478375013a1b944bf8096813b10fc7b340979516294a047c0011936003a02bc057103101de2028ec50bc2032203ac141118e3b740ca819116d501962b88d50807f1f1414087aa806732d4000402b9ca21f12008c7b505021f3a007c15300ea00640088033005627dc007801910ea25ac51640338002004400c825d0066299c7cd8109002600fc37681150942019201fc00100320044019803f00ee3e6c1af809d008101de09d826b02dd00ce007801904ba00040ac84708023) (ReplayFast.packedGroup 6 0x22ec3188bf3003a10b44fc8006802f001400782bd11aa351a006c00b001e000c004800d002e035476b8c08802f002c00280e5001200346988003001e0af404a86ad0d56100c2fd8839103220f425f85e90e2a012c0158139090e150c6e28c3280170094001800f0016008c0498016804b000c0078093000a0cf4061802303be01fc01380250dca228a012c005001e22142e68c99005a2292011c4f10009007e007858b19ae0d2c2e7400582a6000c004800504ba007c0628a670046286a00fc00500060024012807b00f234c4017801f001b0034001402f8006097400480ef1435007e697801f08f209fc3da40258012003c049800b14cd0016002802f10322fcc420883b01b6001e0fb83e917f10016017835f000a210441e80f7001e0a7c41d8aa9132e18740598030800b0014007800306be002405685470cd2162c04f8007004900c662f809c805f000c0028013801e00240068bfd0066029c0ce8163053602f4018807f0142302405b80be800b21040098005005e121427084df107a03dc40c8bf30f1201c471a8cdd114100be00980050006003c049883d10721fcc59e8b3111de11ec197872100571f143f980090f56392c61b85570a4a1c04027854c8047002404680328027000c0068005002620f200fc81f104211e4411400d8012003c00685fb012a00cc053824f1295007600480f30636099c1b482bd0076035200dc2071081001600d80051072210440c862d10762fcc62c812c8037000c2f8800f001b30746dd80dc800b0d7c001800f012600e400688391082000c00780930f8a17c41af8669003e2c0441a80071052001400d87f31c96193c6f781708037009c60e8022801b00243d5400b801e01fc006400382a60024007801d0006006c01585d70172221427985070d561aa405984bd10321eac41b883d10761fcc16b81f7001607fc49c8676801700ac2eb801d0006003c44285070d5602e440c82d7106e02c43a387f30e3a002a015c01b0012007400186bf0a8e16a4028851910321eac41b883d03761aac16c82d704fe03dc25c889f0f2200ac3e28a3d14da10cc31e80f91ec900ae015800e80370104001400d8012003c6b281b9011a3b5c09180868007006c0068009007e210441b8003107900ae03b8bf68037006c00480111a6205ac006801d0a8e210441b883d006a1fca00dc01d001e01bc04c8cc901e20c3c01883c313ae18643628840801b003400d80218bae1aac14a80b3097a206416b88411076036c4d0401b801a19a400e8547001216a40568021143600ac3d584f3108220dc3e2881917f631f45728829000a2fcc01786a90d5612f444f87150e7a1cb4021836106ca1b1400d8d16805f17ac00281310e2a1e143968bcf008614bc6568363183100867c0801c801b003c14f835f001a175c14a86ab0166004425e8837107600843e2400d8022007431f800906be003c5728045105213cc01f88410f561f1464c85cd0e321aac35480a3097a235c0064021805e027200ec021003a003c02480530172005a029c0490042007400480511436146435486ab150a12f425f8819107a1eac41b88390f8a0b5c2178a3b147a2d8c44f87151eca0f34441872d093a03cc0214051801e01fc51a404980420106007802981ca0102010c0210bae0074014835f00921aa2014c021148a175c007829f0d560a5425e84bf005100e6007829f108207cc41c4021833e007401080490d5a1aa40d9881905b220dc41c80391081012603588408057002421f802b0f550086007801d06be01143768021004e1aa435685cd036601240fe891f016a00c2024c01d06be0114004899d0b461eac08f803f108220dc41c87c51052032c580800500e6241a022c0091d6e0162010c35f001212d421f84b9097a12fc3d5803f108220dc41c87c50dda014c0108828807331f456f402d833a02f2010c56f00190076007829f004200b401c85d7017201141f186a90166206425e883d107220ec3f982d70b3e1d4c00e40458042003c01c804191aa02ba01cc02101ca05ac41e8519106e0e0407b8a05112a12fc028402d801e002403f807501763b5c0424021833e00440b5866900121eac40c8841106e008441c402b903220d452f88408053027474e81a5109e215c4288d9f1e31009e19c819b0185008613f8028803f126c02040098012054a001c0030f89004e41c884108f220ea004c01f0012004c2508021005600b42b380a9172a25244948541004e0f0401c852b1abe290c72a83a703123c8c088818f12cd00b600f84a1005600b402480130012015443a86a9096a12f425f8819107a1fcc3e281ff13c628f4355845508660b5c44f8045063213947dc836c8057003c004801f004200ac02a801702d2029a02ac04900422a2c0644049804200242e68049107a174402a84471075015602480210b9a0024009858f005a20f42f480550d5a011600988190fe60114420405590321a9c3e2884100aa2baa024c00900920174032807c80bb0124010800900ba1694012405d878e003c0098009003e00840158063009221d402e86ad0366206441e87f30f8a20e416c85e701ae279202ec01310ea007c279800900c612f425f88190d4e20f43e285e903fe1c1c39f80ce8093003c00480210b9a04e4063883d0a8617446e28c33107500ae03680f48043007c27980130012))) (q (q (ReplayFast.packedGroup 3 0x21c40018019000e0036001804d1071001e002800f0182001a005c0030ace003c041808100d1001e00280cd00360014001800f01260062002c0150007002c0078005001a02e40038003001200cc01e829a801b000c0098007800e054a005c009001e0014001807f01763b5c05f4007801e001400180090016003405c80070cfa0af406a8ed7056a0d4445d8061002e00744b4899c803b003c002800d000e002c05c80090cfa0af400180d51dae0ae40c28d310f5620643f9883d107636b45f982d7003a174401b4017887e06aa003c00b0012003c002800d017234c40018057002e035476b82b510721eac40c87f31076) (ReplayFast.packedGroup 2 0x4e4002858f011e109c04d8009000e00340d08046801b003c5fe80048017001c7bd8002800f001c01e8004800f003c014801100423e04002c153000600640018871001e001c0028009012604e40018567001a002c0458ed70c8a0ad41a888bb19d611d400986a90b9a293a009c4b5087e371c6d140078006)) (q (ReplayFast.packedGroup 1 0x30fc008400180163c2c0078095001a001c0048000802300141af855f001219a400280ad0a8e027a006c00b003e0012005c00700b6000a003c00b001e) (ReplayFast.packedGroup 0 0x1530002001c689800280030004003808900050006002800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437641 : (runProg 6 (evenMask 217) (s2437641,get4 s2437641 0) p2437641).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h42 h58 h59 h60 h61 h64 h105 h107 h122 h125 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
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
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u45 := (R (R (R Z4114 u42 42) u106 106) u109 109)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z792 81)
  have good : Claims4 f s2437641 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1184 u8 8),(R (R (R Z1904 u69 69) u97 97) u109 109),Z2788⟩,⟨Z567,(R u60 Z1395 60),(R Z2059 u72 72),Z2890⟩,⟨(R Z760 u8 8),Z1526,(R (R Z2460 u64 64) u176 176),Z3321⟩,⟨Z1002,Z1629,(R u60 Z2662 60),Z3670⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4097,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1229 57),(R u70 Z1946 70),Z2810⟩,⟨(R (R (R Z632 u69 69) u73 73) u109 109),Z1429,(R u107 Z2256 107),(R u57 Z2927 57)⟩,⟨(R u81 (R u65 Z821 65) 81),Z1544,(R u57 Z2496 57),Z3385⟩,⟨(R u6 Z1060 6),Z1705,(R Z2695 u124 124),Z4016⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R (R Z4122 u42 42) u106 106),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,Z1322,(R u71 Z1991 71),Z2834⟩,⟨(R u70 Z674 70),Z1483,Z2343,Z3231⟩,⟨Z886,Z1566,(R (R Z2591 u113 113) u122 122),Z3488⟩,⟨(R u70 Z1099 70),(R u107 Z1780 107),(R (R Z2725 u61 61) u181 181),Z4035⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u73 73),Z4158,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1378,Z2023,Z2854⟩,⟨(R u71 Z717 71),Z1505,(R u45 Z2398 45),Z3298⟩,⟨(R u81 Z935 81),Z1590,(R (R Z2644 u113 113) u123 123),Z3602⟩,⟨(R u71 Z1142 71),Z1835,Z2764,Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4082,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1194,(R u6 Z1915 6),Z2793⟩,⟨Z576,Z1406,(R u107 (R u105 Z2200 105) 107),Z2894⟩,⟨Z771,Z1531,Z2470,Z3328⟩,⟨Z1019,Z1635,(R u60 Z2667 60),Z3743⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4102 u42 42) u106 106),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1269,(R u70 Z1951 70),Z2814⟩,⟨(R u6 Z644 6),Z1445,(R u45 Z2278 45),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z845,Z1549,Z2541,Z3412⟩,⟨(R u6 Z1069 6),(R (R (R Z1741 u66 66) u97 97) u106 106),Z2700,Z4020⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u106 106),Z4143,(R (R (R Z471 u66 66) u73 73) u106 106),(R (R (R Z471 u66 66) u73 73) u106 106)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1999 71),Z2838⟩,⟨Z682,Z1487,Z2371,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z905,Z1571,Z2601,Z3500⟩,⟨Z1110,Z1800,(R (R Z2751 u113 113) u125 125),Z4041⟩⟩,⟨⟨⟨Z532,Z4164,Z532,Z532⟩,(R u60 Z1382 60),(R Z2034 u8 8),Z2859⟩,⟨(R u71 Z727 71),Z1511,Z2416,Z3305⟩,⟨(R Z949 u67 67),(R (R Z1610 u64 64) u160 160),Z2648,Z3611⟩,⟨(R u71 Z1152 71),Z1846,Z2768,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4086,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1204,(R u6 Z1923 6),Z2802⟩,⟨Z580,Z1413,(R u107 Z2214 107),Z2900⟩,⟨Z778,Z1535,Z2482,Z3372⟩,⟨(R u81 Z1035 81),Z1639,Z2679,Z3820⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4108,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),Z2819⟩,⟨(R u6 Z651 6),(R (R Z1454 u61 61) u157 157),(R (R (R u45 (R Z2301 u41 41) 45) u61 61) u173 173),Z3199⟩,⟨Z863,Z1555,(R (R Z2562 u58 58) u178 178),Z3424⟩,⟨(R u6 Z1076 6),Z1746,Z2706,Z4026⟩⟩,⟨⟨⟨Z480,Z4148,Z480,Z480⟩,Z1365,(R u71 Z2004 71),Z2843⟩,⟨(R u7 Z695 7),Z1492,(R (R Z2380 u106 106) u109 109),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z921 u3 3) u17 17),Z1576,(R (R Z2615 u59 59) u179 179),Z3519⟩,⟨(R u7 Z1120 7),(R Z1822 u164 164),Z2755,Z4046⟩⟩,⟨⟨(R Z552 u140 140),Z1387,Z2040,Z2875⟩,⟨Z739,Z1516,(R Z2432 u109 109),(R Z3312 u124 124)⟩,⟨(R Z975 u148 148),Z1615,(R u60 Z2652 60),Z3635⟩,⟨Z1158,Z1851,Z2780,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4091 u42 42) u106 106),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1213 u72 72),(R u70 Z1938 70),Z2806⟩,⟨(R Z601 u5 5),(R Z1425 u124 124),Z2241,Z2908⟩,⟨(R Z787 u72 72),Z1539,Z2486,Z3378⟩,⟨(R u81 Z1043 81),(R u1 Z1653 1),Z2686,Z3854⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4117 u42 42) u106 106),(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1976 7),Z2824⟩,⟨(R u70 Z667 70),(R (R Z1479 u89 89) u125 125),(R u45 Z2332 45),(R Z3208 u125 125)⟩,⟨(R u81 Z875 81),Z1562,Z2583,Z3443⟩,⟨(R u70 Z1091 70),(R (R Z1768 u3 3) u43 43),Z2719,Z4031⟩⟩,⟨⟨⟨Z506,Z4153,Z506,Z506⟩,(R Z1373 u123 123),Z2016,Z2847⟩,⟨(R u7 Z703 7),Z1497,(R u45 Z2386 45),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u81 Z928 81),Z1584,Z2627,Z3547⟩,⟨(R u7 Z1127 7),Z1826,Z2759,Z4050⟩⟩,⟨⟨Z556,(R u60 Z1391 60),Z2048,(R (R Z2884 u64 64) u184 184)⟩,⟨Z751,Z1520,Z2444,Z3317⟩,⟨Z998,Z1624,(R u60 Z2658 60),Z3645⟩,⟨Z1174,(R u45 Z1869 45),Z2784,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z4077,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,(R Z1186 u8 8),Z1905,Z2790⟩,⟨Z569,Z1402,(R Z2060 u72 72),Z2891⟩,⟨(R Z761 u8 8),Z1528,(R (R Z2461 u64 64) u176 176),Z3323⟩,⟨Z1003,Z1631,(R u60 Z2664 60),Z3689⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4098,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2811⟩,⟨Z633,Z1430,(R u107 Z2258 107),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u81 (R u65 Z824 65) 81),Z1545,(R u57 Z2499 57),Z3386⟩,⟨(R u6 Z1063 6),(R (R Z1715 u2 2) u42 42),(R Z2697 u124 124),Z4017⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),Z4140,(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,Z1333,(R u71 Z1993 71),Z2835⟩,⟨(R u70 Z676 70),Z1484,Z2345,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z889,Z1567,(R (R Z2592 u113 113) u122 122),Z3489⟩,⟨(R u70 Z1100 70),(R u107 Z1789 107),(R (R Z2726 u61 61) u181 181),Z4036⟩⟩,⟨⟨⟨Z527,Z4160,Z527,Z527⟩,(R u60 Z1379 60),Z2025,Z2855⟩,⟨(R u71 Z720 71),Z1508,(R u107 Z2413 107),Z3299⟩,⟨(R u81 Z937 81),Z1595,(R Z2645 u123 123),Z3606⟩,⟨(R u71 Z1144 71),Z1837,Z2765,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4083,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1196,(R u6 Z1918 6),Z2794⟩,⟨Z577,Z1407,(R u107 (R u105 Z2207 105) 107),Z2895⟩,⟨Z772,Z1532,Z2471,Z3351⟩,⟨(R (R Z1025 u5 5) u17 17),Z1636,Z2674,Z3756⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4105,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1274,Z1952,Z2815⟩,⟨(R u6 Z647 6),(R (R Z1450 u61 61) u157 157),(R u45 Z2280 45),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z856,Z1550,Z2548,Z3413⟩,⟨(R u6 Z1071 6),(R (R (R Z1743 u66 66) u97 97) u106 106),Z2701,(R (R Z4021 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u106 106),Z4145,(R (R (R Z472 u66 66) u73 73) u106 106),(R (R (R Z472 u66 66) u73 73) u106 106)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z2000 71),Z2839⟩,⟨Z686,Z1488,(R (R Z2376 u106 106) u109 109),Z3245⟩,⟨Z907,Z1572,Z2607,Z3501⟩,⟨(R u7 Z1113 7),Z1806,(R (R Z2752 u113 113) u125 125),Z4042⟩⟩,⟨⟨⟨Z538,Z4167,Z538,Z538⟩,(R u60 Z1384 60),(R Z2035 u8 8),Z2860⟩,⟨(R u71 Z729 71),Z1512,Z2418,Z3306⟩,⟨Z951,(R (R Z1611 u64 64) u160 160),(R u60 Z2649 60),Z3613⟩,⟨(R u71 Z1153 71),Z1847,Z2770,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4088,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1207,(R u6 Z1924 6),Z2803⟩,⟨(R u45 Z590 45),Z1415,(R (R u107 Z2221 107) u123 123),Z2903⟩,⟨Z781,Z1536,Z2483,Z3373⟩,⟨(R u81 Z1037 81),(R u1 Z1644 1),Z2680,Z3823⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4109,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),Z2820⟩,⟨(R u6 Z653 6),(R (R Z1476 u89 89) u125 125),(R (R (R u45 (R Z2302 u41 41) 45) u61 61) u173 173),(R (R Z3205 u122 122) u125 125)⟩,⟨(R (R Z866 u2 2) u17 17),Z1558,(R (R Z2563 u58 58) u178 178),Z3425⟩,⟨(R u6 Z1077 6),Z1749,Z2707,Z4027⟩⟩,⟨⟨⟨Z486,Z4149,Z486,Z486⟩,(R (R Z1370 u89 89) u123 123),Z2005,Z2844⟩,⟨(R u7 Z697 7),Z1493,Z2382,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z924 u3 3) u17 17),Z1578,(R (R Z2616 u59 59) u179 179),Z3524⟩,⟨(R u7 Z1122 7),(R Z1823 u164 164),Z2756,Z4047⟩⟩,⟨⟨(R Z553 u140 140),(R u60 Z1388 60),Z2042,(R (R Z2880 u64 64) u184 184)⟩,⟨Z745,Z1517,Z2435,(R Z3313 u124 124)⟩,⟨(R Z976 u148 148),Z1617,Z2653,Z3641⟩,⟨Z1163,Z1852,Z2781,(R (R Z4066 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4094,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1220 57),(R u70 Z1940 70),Z2807⟩,⟨Z609,(R Z1426 u124 124),(R u60 Z2242 60),Z2909⟩,⟨(R Z789 u72 72),Z1540,Z2487,Z3380⟩,⟨Z1045,Z1693,Z2689,Z3866⟩⟩,⟨⟨⟨Z421,(R (R Z4118 u42 42) u106 106),Z421,Z421⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1977 7),Z2829⟩,⟨(R u70 Z668 70),(R (R Z1480 u89 89) u125 125),(R u45 Z2333 45),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u81 Z876 81),Z1563,(R (R Z2588 u113 113) u122 122),Z3469⟩,⟨(R u70 Z1093 70),(R (R Z1772 u3 3) u43 43),(R (R Z2721 u61 61) u181 181),Z4032⟩⟩,⟨⟨⟨(R u107 Z507 107),Z4154,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1374 u89 89) u123 123),Z2017,Z2849⟩,⟨(R u7 Z704 7),Z1499,Z2390,Z3292⟩,⟨Z929,Z1585,(R (R Z2641 u113 113) u123 123),Z3550⟩,⟨(R u7 Z1129 7),Z1828,Z2760,Z4051⟩⟩,⟨⟨Z558,Z1392,Z2049,(R (R Z2885 u64 64) u184 184)⟩,⟨Z752,Z1522,Z2450,Z3318⟩,⟨Z999,Z1625,Z2659,Z3651⟩,⟨Z1176,(R Z1875 u5 5),Z2785,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4078,Z161,Z161⟩,(R Z1187 u8 8),(R u6 Z1912 6),Z2791⟩,⟨Z574,Z1403,(R Z2061 u72 72),Z2892⟩,⟨(R Z763 u8 8),Z1529,Z2463,Z3325⟩,⟨Z1004,Z1633,(R u60 Z2665 60),Z3690⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4100,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R u70 Z1949 70),Z2812⟩,⟨(R u6 Z641 6),Z1431,Z2267,Z3158⟩,⟨(R u81 (R u65 Z830 65) 81),Z1546,(R u57 Z2502 57),Z3388⟩,⟨(R u6 Z1065 6),(R (R Z1718 u2 2) u42 42),(R Z2698 u124 124),Z4018⟩⟩,⟨⟨⟨Z459,Z4141,Z459,Z459⟩,Z1336,(R u71 Z1994 71),Z2836⟩,⟨(R u70 Z677 70),Z1485,(R Z2355 u42 42),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z897 u66 66),Z1569,(R Z2593 u122 122),Z3491⟩,⟨(R u70 Z1102 70),(R (R Z1795 u67 67) u97 97),(R (R Z2747 u113 113) u125 125),(R (R Z4037 u42 42) u106 106)⟩⟩,⟨⟨⟨Z528,Z4161,Z528,Z528⟩,Z1380,Z2028,Z2856⟩,⟨(R u71 Z723 71),Z1509,(R u107 Z2414 107),Z3300⟩,⟨(R u81 Z939 81),Z1601,(R (R Z2646 u113 113) u123 123),Z3608⟩,⟨(R u71 Z1146 71),Z1839,Z2766,Z4058⟩⟩⟩,⟨⟨⟨⟨Z187,Z4084,Z187,Z187⟩,Z1198,(R u6 Z1920 6),Z2796⟩,⟨Z578,Z1409,(R u107 (R u105 Z2209 105) 107),Z2896⟩,⟨Z775,Z1533,Z2474,Z3352⟩,⟨(R (R Z1027 u5 5) u17 17),Z1637,Z2676,Z3816⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4106,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1291 u58 58) u154 154),Z1958,Z2817⟩,⟨(R u6 Z648 6),(R (R Z1451 u61 61) u157 157),(R (R (R u45 (R Z2297 u41 41) 45) u61 61) u173 173),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z858,Z1552,Z2551,Z3415⟩,⟨(R u6 Z1073 6),(R (R (R Z1744 u66 66) u97 97) u106 106),Z2703,Z4024⟩⟩,⟨⟨⟨Z474,Z4146,Z474,Z474⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z2002 71),Z2840⟩,⟨(R u7 Z691 7),Z1490,(R (R Z2377 u106 106) u109 109),Z3246⟩,⟨Z916,Z1573,Z2610,Z3505⟩,⟨(R u7 Z1116 7),Z1812,Z2753,Z4043⟩⟩,⟨⟨(R Z550 u140 140),(R u60 Z1385 60),Z2038,Z2862⟩,⟨(R u71 Z732 71),Z1513,(R u107 Z2425 107),Z3310⟩,⟨Z957,(R (R Z1612 u64 64) u160 160),Z2650,Z3632⟩,⟨(R u71 Z1155 71),Z1849,Z2771,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4089,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1210 u72 72),(R u6 Z1925 6),Z2804⟩,⟨(R u45 Z596 45),Z1418,Z2223,Z2906⟩,⟨Z784,Z1537,Z2484,Z3375⟩,⟨Z1039,(R u1 Z1647 1),Z2683,Z3824⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4115 u42 42) u106 106),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1973 7),Z2821⟩,⟨(R u70 Z661 70),(R (R Z1477 u89 89) u125 125),Z2329,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z868 u2 2) u17 17),Z1560,(R (R Z2565 u58 58) u178 178),Z3427⟩,⟨(R u70 Z1086 70),Z1752,Z2712,Z4028⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4151,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R (R Z1371 u89 89) u123 123),Z2011,Z2845⟩,⟨(R u7 Z700 7),Z1494,(R u45 Z2384 45),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u81 Z925 81),Z1579,(R (R Z2618 u59 59) u179 179),Z3545⟩,⟨(R u7 Z1124 7),(R Z1824 u164 164),Z2757,Z4048⟩⟩,⟨⟨Z554,Z1389,Z2043,(R (R Z2881 u64 64) u184 184)⟩,⟨Z746,Z1518,Z2439,(R Z3315 u124 124)⟩,⟨(R Z977 u148 148),Z1621,(R u60 Z2655 60),Z3642⟩,⟨Z1170,(R u45 Z1860 45),Z2782,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4095,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1223 57),(R u70 Z1941 70),Z2808⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z1427 u124 124),(R u60 Z2243 60),Z2910⟩,⟨(R Z790 u72 72),Z1541,(R u57 Z2490 57),Z3382⟩,⟨(R u81 Z1048 81),Z1696,Z2692,Z3868⟩⟩,⟨⟨⟨Z424,(R (R Z4119 u42 42) u106 106),Z424,Z424⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1978 7),Z2832⟩,⟨(R u70 Z670 70),Z1481,(R u45 Z2337 45),(R Z3210 u122 122)⟩,⟨(R u81 Z880 81),Z1564,(R (R Z2589 u113 113) u122 122),Z3470⟩,⟨(R u70 Z1095 70),(R u107 Z1777 107),(R (R Z2722 u61 61) u181 181),Z4033⟩⟩,⟨⟨⟨(R u107 Z510 107),Z4156,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1375,Z2019,Z2850⟩,⟨(R u7 Z706 7),Z1500,Z2392,Z3293⟩,⟨Z931,Z1586,(R (R Z2642 u113 113) u123 123),Z3560⟩,⟨(R u7 Z1130 7),Z1829,Z2761,(R (R Z4052 u42 42) u106 106)⟩⟩,⟨⟨Z564,(R u60 Z1393 60),Z2051,Z2887⟩,⟨Z755,Z1523,(R (R Z2456 u64 64) u176 176),Z3319⟩,⟨Z1000,Z1626,Z2660,Z3661⟩,⟨Z1178,Z1881,Z2786,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R Z4079 u42 42) u106 106),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1189 u8 8),(R u6 Z1914 6),Z2792⟩,⟨Z575,Z1404,(R u107 (R u105 Z2198 105) 107),Z2893⟩,⟨Z768,Z1530,Z2469,Z3327⟩,⟨Z1013,Z1634,Z2666,Z3696⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4101,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1237 u17 17),(R u70 Z1950 70),Z2813⟩,⟨(R u6 Z642 6),Z1436,(R (R Z2275 u106 106) u124 124),Z3178⟩,⟨(R (R (R u81 Z840 81) u89 89) u113 113),Z1547,(R u57 Z2505 57),Z3390⟩,⟨(R u6 Z1067 6),Z1731,(R Z2699 u124 124),Z4019⟩⟩,⟨⟨⟨(R (R (R Z469 u66 66) u73 73) u106 106),Z4142,(R (R (R Z469 u66 66) u73 73) u106 106),(R (R (R Z469 u66 66) u73 73) u106 106)⟩,(R (R Z1344 u59 59) u155 155),(R u71 Z1997 71),Z2837⟩,⟨(R u70 Z679 70),Z1486,Z2369,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z898,Z1570,Z2594,Z3495⟩,⟨(R u70 Z1103 70),Z1799,(R (R Z2748 u113 113) u125 125),Z4040⟩⟩,⟨⟨⟨Z529,Z4163,Z529,Z529⟩,Z1381,(R Z2033 u8 8),Z2857⟩,⟨(R u71 Z726 71),Z1510,(R u107 Z2415 107),Z3304⟩,⟨Z942,(R (R Z1609 u64 64) u160 160),Z2647,Z3610⟩,⟨(R u71 Z1150 71),Z1841,Z2767,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4085,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1200,(R u6 Z1921 6),Z2797⟩,⟨Z579,Z1412,(R u107 (R u105 Z2211 105) 107),Z2898⟩,⟨Z777,Z1534,Z2476,Z3353⟩,⟨Z1032,Z1638,Z2677,Z3817⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4107,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),Z2818⟩,⟨(R u6 Z650 6),(R (R Z1453 u61 61) u157 157),(R (R (R u45 (R Z2299 u41 41) 45) u61 61) u173 173),Z3198⟩,⟨Z860,Z1553,Z2560,Z3417⟩,⟨(R u6 Z1074 6),(R (R Z1745 u66 66) u106 106),Z2704,Z4025⟩⟩,⟨⟨⟨Z477,Z4147,Z477,Z477⟩,Z1353,(R u71 Z2003 71),Z2841⟩,⟨(R u7 Z694 7),Z1491,(R (R Z2378 u106 106) u109 109),Z3247⟩,⟨(R (R Z919 u3 3) u17 17),Z1575,Z2613,Z3517⟩,⟨(R u7 Z1118 7),(R Z1820 u164 164),Z2754,Z4044⟩⟩,⟨⟨(R Z551 u140 140),Z1386,Z2039,Z2863⟩,⟨Z735,Z1514,(R u107 Z2427 107),(R Z3311 u124 124)⟩,⟨(R Z973 u148 148),(R (R Z1613 u64 64) u160 160),Z2651,Z3633⟩,⟨(R u71 Z1156 71),Z1850,Z2776,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4090,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1212 u72 72),(R u70 Z1935 70),Z2805⟩,⟨(R u45 Z599 45),(R Z1424 u124 124),(R u60 Z2240 60),Z2907⟩,⟨(R Z786 u72 72),Z1538,Z2485,Z3376⟩,⟨(R u81 Z1041 81),(R u1 Z1650 1),Z2685,Z3825⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4116 u42 42) u106 106),(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1974 7),Z2823⟩,⟨(R u70 Z664 70),(R Z1478 u125 125),(R u45 Z2331 45),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u81 Z873 81),Z1561,(R (R Z2567 u58 58) u178 178),Z3441⟩,⟨(R u70 Z1089 70),Z1758,Z2713,Z4030⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u43 43),Z4152,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R (R Z1372 u89 89) u123 123),Z2013,Z2846⟩,⟨(R u7 Z701 7),Z1496,(R u45 Z2385 45),(R Z3261 u125 125)⟩,⟨(R u81 Z926 81),Z1581,(R (R Z2619 u59 59) u179 179),Z3546⟩,⟨(R u7 Z1126 7),(R Z1825 u164 164),Z2758,Z4049⟩⟩,⟨⟨Z555,(R u60 Z1390 60),Z2045,(R (R Z2883 u64 64) u184 184)⟩,⟨Z749,Z1519,Z2440,(R Z3316 u124 124)⟩,⟨Z996,Z1623,(R u60 Z2656 60),Z3644⟩,⟨Z1172,(R u45 Z1866 45),Z2783,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4096,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),(R u70 Z1944 70),Z2809⟩,⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z1428,(R u107 Z2254 107),Z2911⟩,⟨(R Z791 u72 72),Z1543,(R u57 Z2493 57),Z3384⟩,⟨(R Z1054 u69 69),Z1699,(R Z2694 u124 124),Z4015⟩⟩,⟨⟨⟨Z433,(R (R Z4121 u42 42) u106 106),Z433,Z433⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2833⟩,⟨(R u70 Z673 70),Z1482,(R u45 Z2339 45),Z3211⟩,⟨Z882,Z1565,(R Z2590 u113 113),Z3472⟩,⟨(R u70 Z1097 70),Z1778,(R (R Z2724 u61 61) u181 181),Z4034⟩⟩,⟨⟨⟨(R u107 Z519 107),Z4157,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1376,Z2022,Z2853⟩,⟨(R u71 Z714 71),Z1502,(R u45 Z2396 45),Z3294⟩,⟨Z933,Z1587,(R Z2643 u113 113),Z3598⟩,⟨(R u71 Z1139 71),Z1832,Z2762,Z4055⟩⟩,⟨⟨Z565,(R u60 Z1394 60),Z2054,Z2888⟩,⟨Z758,Z1525,(R (R Z2458 u64 64) u176 176),Z3320⟩,⟨Z1001,Z1628,(R u60 Z2661 60),Z3663⟩,⟨Z1181,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2787,Z4075⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437641 ok2437641)
