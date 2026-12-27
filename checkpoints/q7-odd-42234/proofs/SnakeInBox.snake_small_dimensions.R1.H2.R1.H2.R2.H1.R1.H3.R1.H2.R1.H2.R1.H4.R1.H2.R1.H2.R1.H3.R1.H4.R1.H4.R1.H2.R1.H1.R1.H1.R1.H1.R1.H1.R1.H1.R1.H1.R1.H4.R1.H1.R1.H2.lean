import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419347121) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 3441021) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 6376087579)) (node (node (lf 647215) (lf 17249067257) (lf 647215) (lf 647215)) (node (lf 57728185999397) (lf 14362001415) (lf 57728185999397) (lf 57728185999397)) (lf 14161600707) (lf 9371950412022486253726)) (node (node (lf 47830836387863) (lf 3178785) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 102265856147496) (lf 12819243183) (lf 12819243183)) (lf 13758980291) (lf 61029808365607)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 131956025983066) (lf 103366241058964) (lf 103366241058964)) (lf 14430150867) (lf 13429734148748914294828))) (node (node (node (lf 873787397950718084) (lf 1859763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 1187845) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 8389353557)) (node (node (lf 663569) (lf 3195139) (lf 663569) (lf 663569)) (node (lf 1044931881915957384) (lf 17046683655) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14295867589) (lf 9445746397715736690848)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702697) (lf 123157382692916) (lf 11879702697) (lf 11879702697)) (lf 15906480331) (lf 62129454243941)) (node (node (lf 12684861589) (lf 3359067) (lf 12684861589) (lf 12684861589)) (node (lf 104465887019158) (lf 16644882534) (lf 104465887019158) (lf 104465887019158)) (lf 119311307530389) (lf 139104127590605))) (node (node (node (lf 1237127) (lf 2072701) (lf 1237127) (lf 1237127)) (node (lf 25841275035683) (lf 14362386518) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866551) (lf 69825498701911)) (node (node (lf 14161191059) (lf 3178765) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 118211393151171) (lf 1859779)) (node (node (lf 10330428900450345598984) (lf 3408183) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959840803) (lf 138550679928886) (lf 3959840803) (lf 3959840803)) (lf 13893198023) (lf 16175145189)) (node (node (lf 12819095707) (lf 3391845) (lf 12819095707) (lf 12819095707)) (lf 32439015923739) (lf 1540282755446259734) (lf 140203907735783))) (node (node (node (lf 9887797121271134814212) (lf 141304358887647) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 140750240579744) (lf 140202833862871)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992677) (lf 92369177608216) (lf 12684992677) (lf 12684992677)) (lf 14564237449) (lf 128108474425541)) (node (node (lf 50031738724379) (lf 3277119) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 126458065109076) (lf 29140480991253) (lf 29140480991253)) (lf 15101206733) (lf 16040878251)) (node (node (lf 10805813401) (lf 3441009) (lf 10805813401) (lf 10805813401)) (lf 846779546229620890) (lf 123709622509721) (lf 62129856716849)))) (node (node (node (node (lf 548883) (lf 8892402629997261095088) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 3359103) (lf 15235113123) (lf 15235113123)) (lf 12685058205) (lf 122610245066955)) (node (node (lf 1695889) (lf 141304224751841) (lf 1695889) (lf 1695889)) (node (lf 89464347826474012186542088) (lf 15033171975) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1613893) (lf 6510223393)) (node (node (lf 47832447049751) (lf 3227941) (lf 47832447049751) (lf 47832447049751)) (node (lf 16040452267) (lf 123156577386536) (lf 16040452267) (lf 16040452267)) (lf 14698537163) (lf 13208364209916567371814)) (node (node (lf 1286173) (lf 3375445) (lf 1286173) (lf 1286173)) (node (lf 31339772698647) (lf 125359358771296) (lf 31339772698647) (lf 31339772698647)) (lf 14698602707) (lf 16175177933))) (node (node (node (lf 303109) (lf 140754200363224) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 10201636888) (lf 125905692565667) (lf 125905692565667)) (lf 11732696719070832476190) (lf 8389402709)) (node (node (lf 1712273) (lf 3285391) (lf 1712273) (lf 1712273)) (node (lf 32438613270563) (lf 11274616849) (lf 32438613270563) (lf 32438613270563)) (lf 8412670172895966150788) (lf 6778806339)) (node (node (lf 7895918115861830975622) (lf 3522861) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 16644472884) (lf 132503030833321) (lf 132503030833321)) (lf 1062963875027697860) (lf 1621353597059760168)) (node (node (lf 6375612447) (lf 3342685) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813353) (lf 138554572243056) (lf 31339772813353) (lf 31339772813353)) (lf 118761551708308) (lf 69826572574823))) (node (node (node (lf 9739988966106397196292) (lf 140754468831420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003282983) (lf 15033475168) (lf 56628003282983) (lf 56628003282983)) (lf 9371806279240076607646) (lf 52232909938767)) (node (node (lf 12013756563) (lf 3293453) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 15301640209) (lf 4094042157) (lf 4094042157)) (lf 8486466157489704943750) (lf 57731139264581)) (node (node (lf 119307280507029) (lf 3522871) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 16040714439) (lf 15638241449)) (node (node (lf 14966841503) (lf 3539301) (lf 14966841503) (lf 14966841503)) (lf 94905178124557991190806554) (lf 122609976533143) (lf 140203907735727))) (node (node (node (lf 1286277) (lf 140754603065566) (lf 1286277) (lf 1286277)) (node (lf 127005875298467) (lf 10200743943) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 1433647) (lf 116558433779736) (lf 1433647) (lf 1433647)) (lf 1044953874766020804) (lf 128108474179749)) (node (node (lf 10404224882845128286226) (lf 3195205) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 139652204838996) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8855446076609906966672) (lf 130857723248810)) (node (node (lf 1335331) (lf 3391859) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 15101272277) (lf 13577312605488510795824)))) (node (node (node (node (lf 1335429) (lf 1007715) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 3473791) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971885) (lf 122060489244826)) (node (node (lf 1433759) (lf 17249050849) (lf 1433759) (lf 1433759)) (node (lf 92919941079177) (lf 15435874311) (lf 92919941079177) (lf 92919941079177)) (lf 11953868503918561476612) (lf 123710025113761)) (node (node (lf 84023517546408279781031942) (lf 3227943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8781505959783715651750) (lf 16644374568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 4093878293) (lf 3490133) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 138553498501216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14698569875) (lf 15906676909))) (node (node (node (lf 1351813) (lf 140754200363224) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 12080685108) (lf 125906229469349) (lf 125906229469349)) (lf 17114325179) (lf 8389304397)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (node (lf 11745468587) (lf 12214255633) (lf 11745468587) (lf 11745468587)) (lf 12027664488512300269574) (lf 13060754226330580041762)) (node (node (lf 1253401) (lf 3309873) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (lf 7449747535) (lf 128108608659625)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 1405154423445291032) (lf 139654889193596) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1761367) (lf 69826572574767))) (node (node (node (lf 237585) (lf 2089087) (lf 237585) (lf 237585)) (node (lf 56628540203047) (lf 15436128358) (lf 56628540203047) (lf 56628540203047)) (lf 12819243169) (lf 69825364418639)) (node (node (lf 46731190509587) (lf 3244303) (lf 46731190509587) (lf 46731190509587)) (node (lf 90673421238059478307651620) (lf 16107044881) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14564335815) (lf 55531981545509)) (node (node (lf 720660063086346376) (lf 3309881) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (lf 62128917192783) (lf 16712016041)) (node (node (lf 53328528777241) (lf 3457383) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 999917878962077846) (lf 17114718415))) (node (node (node (lf 1679517) (lf 1153061708313116862) (lf 1679517) (lf 1679517)) (node (lf 8486322021408760414342) (lf 12080021511) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5033746499) (lf 140202699612319)) (node (node (lf 6641530511650192507012) (lf 3408153) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 125354526933016) (lf 3154468903) (lf 3154468903)) (lf 1044953874766020744) (lf 1044961022799544484)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 126458199326806) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5704933443) (lf 1941613)) (node (node (lf 2886000675) (lf 3539315) (lf 2886000675) (lf 2886000675)) (lf 68723570810909) (lf 14564368537) (lf 141303419363565)))) (node (node (node (node (lf 1597575) (lf 811059) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 1105925) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148527) (lf 6510305365)) (node (node (lf 1187857) (lf 17248952545) (lf 1187857) (lf 1187857)) (node (lf 128104984289445) (lf 2031623) (lf 128104984289445) (lf 128104984289445)) (lf 15369543875) (lf 1153045214564909264)) (node (node (lf 100615985504407) (lf 3424553) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215841098488869093392) (lf 102266661453876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315497029) (lf 1044962122311188646)) (node (node (lf 10537361557) (lf 3424599) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841255) (lf 16644866148) (lf 105015642841255) (lf 105015642841255)) (lf 5704933397) (lf 132507057823949))) (node (node (node (lf 188423) (lf 8389615675) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325167) (lf 1826911)) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452195) (lf 14227767313) (lf 11745452195) (lf 11745452195)) (lf 15503777987) (lf 15369789603)) (node (node (lf 31338296188951) (lf 3473717) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187603) (lf 125356540198966) (lf 3557187603) (lf 3557187603)) (lf 14027448523) (lf 16712016103)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 52232641372183) (lf 16175194343))) (node (node (node (lf 368645) (lf 1720444884832075838) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 2031749) (lf 96218610196643) (lf 96218610196643)) (lf 17248526497) (lf 123710025195727)) (node (node (lf 46732801187861) (lf 3391763) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 16912449553) (lf 15906218155) (lf 15906218155)) (lf 14564253833) (lf 13134550210374361710628)) (node (node (lf 972865490711134344) (lf 3506491) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (lf 14027448525) (lf 16040960171)) (node (node (lf 123705863954589) (lf 3285391) (lf 123705863954589) (lf 123705863954589)) (lf 102816351084699) (lf 136903762043093) (lf 9372026984762097385646))) (node (node (node (lf 385041) (lf 141304359002337) (lf 385041) (lf 385041)) (node (lf 26940786663461) (lf 12482723847) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 8265145767599913156766)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 61029942616163)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366241173668) (lf 139652339056726) (lf 103366241173668) (lf 103366241173668)) (lf 5839151123) (lf 68727060930637)) (node (node (lf 11208532131) (lf 3219847) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 136904298930329) (lf 132507192074417))))) (node (node (node (node (node (lf 286725) (lf 141303419314353) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 3473789) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 6107586587)) (node (node (lf 9961593105864873607174) (lf 141304358904033) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89462576903014139050622984) (lf 14362402902) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235342531) (lf 1843297)) (node (node (lf 47832447000599) (lf 3211553) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 116559507521576) (lf 16040468655) (lf 16040468655)) (lf 14698520779) (lf 56631493189671)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 16644784218) (lf 1499191) (lf 1499191)) (lf 14698586323) (lf 13429788191944442740780))) (node (node (node (lf 1089541) (lf 1728691) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 1089553) (lf 99517145063587) (lf 99517145063587)) (lf 69823216672815) (lf 8389353549)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 1044931881915941000) (lf 17046757502) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 15369609413) (lf 1153045214162190496)) (node (node (lf 118209782145171) (lf 3260715) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 125356405981236) (lf 132503030849705) (lf 132503030849705)) (lf 14027432133) (lf 57731273498665)) (node (node (lf 846764701413228692) (lf 3391835) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 100617260679318) (lf 138553901154406) (lf 100617260679318) (lf 100617260679318)) (lf 119311307415701) (lf 139104127590573))) (node (node (node (lf 1368199) (lf 8389500989) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 14630469637) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 53332690001951)) (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 14630920282) (lf 3020251173) (lf 3020251173)) (lf 127007486173379) (lf 1859747)) (node (node (lf 10330428900450345582600) (lf 3424567) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959840787) (lf 139650191573046) (lf 3959840787) (lf 3959840787)) (lf 14966972619) (lf 132506789388457)) (node (node (lf 14966579355) (lf 3424613) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665770) (lf 12617996332616565440534) (lf 132507192058063))) (node (node (node (lf 1286289) (lf 141304358887615) (lf 1286289) (lf 1286289)) (node (lf 127005875314855) (lf 1187847) (lf 127005875314855) (lf 127005875314855)) (lf 1153025970829394080) (lf 123710025162911)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906218149) (lf 98966247473176) (lf 15906218149) (lf 15906218149)) (lf 15637979273) (lf 128108474425509)) (node (node (lf 32437673615379) (lf 3350935) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538930286629) (lf 131955623329876) (lf 33538930286629) (lf 33538930286629)) (lf 16174948557) (lf 16040681643)) (node (node (lf 15100813469) (lf 3457393) (lf 15100813469) (lf 15100813469)) (lf 855786745484361882) (lf 16711885015) (lf 13577312605488510992464)))) (node (node (node (node (lf 548899) (lf 9445818464107209818288) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 3383707) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091061) (lf 122610245001371)) (node (node (lf 1302663) (lf 17249050873) (lf 1302663) (lf 1302663)) (node (lf 89464347826477860678582280) (lf 15033491552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505150531) (lf 1585320401457250336)) (node (node (lf 84022336846697872777953286) (lf 3309861) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 125355600674856) (lf 12819226791) (lf 12819226791)) (lf 14698504387) (lf 13208337187768711561254)) (node (node (lf 1946378261) (lf 3391829) (lf 1946378261) (lf 1946378261)) (node (lf 34638307680295) (lf 126458870415456) (lf 34638307680295) (lf 34638307680295)) (lf 14430134467) (lf 16175177901))) (node (node (node (lf 565253) (lf 17181909224) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 12819325111) (lf 6510256157)) (node (node (lf 1204243) (lf 3326211) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 11275477032) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630279) (lf 6778806307)) (node (node (lf 7896026202252887867526) (lf 3178801) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174686381) (lf 138550545711156) (lf 16174686381) (lf 16174686381)) (lf 1695823) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3318163) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813337) (lf 139654083887216) (lf 31339772813337) (lf 31339772813337)) (lf 972894631594852500) (lf 62129856897103))) (node (node (node (lf 9740061023700435124228) (lf 17181941948) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 15301640197) (lf 56628540153895) (lf 56628540153895)) (lf 12819341489) (lf 69825364451415)) (node (node (lf 7748434236364146507923) (lf 3326221) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 15302008932) (lf 7315267629) (lf 7315267629)) (lf 14027382981) (lf 57731139264549)) (node (node (lf 88520954929289) (lf 3178809) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (lf 16040845519) (lf 16712081641)) (node (node (lf 8191210140627843104918) (lf 3359079) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 999917878962176198) (lf 17114718439))) (node (node (node (lf 1417349) (lf 140754603065534) (lf 1417349) (lf 1417349)) (node (lf 127005875364007) (lf 10201653272) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 140202699612375)) (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 117657945423896) (lf 3288719399) (lf 3288719399)) (lf 972891882010476680) (lf 130307497435301)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 119861129461846) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1728595) (lf 130857723052202)) (node (node (lf 2617548835) (lf 3424627) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 136904298930389) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597573) (lf 1007699) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3506559) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 122060489179290)) (node (node (lf 1695903) (lf 141303956250849) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 15436144742) (lf 128104447402149) (lf 128104447402149)) (lf 11953940561512599404548) (lf 141302345490593)) (node (node (lf 87421443301523) (lf 3309863) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (lf 663629) (lf 1071984270166999238)) (node (node (lf 237589) (lf 3539285) (lf 237589) (lf 237589)) (node (lf 11437260579666835947542) (lf 139653010145376) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8043744303020015894674) (lf 16980484301))) (node (node (node (lf 1613957) (lf 140754200363224) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 12214255621) (lf 125906229502117) (lf 125906229502117)) (lf 12819292335) (lf 8389304349)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 11611234467) (lf 12215001142) (lf 11611234467) (lf 11611234467)) (lf 12027736546106338197510) (lf 15504023779)) (node (node (lf 18143619768341) (lf 3375413) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (lf 6375989319) (lf 136905372803303)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (lf 1405154423445192728) (lf 52232641470535) (lf 69826438291535))) (node (node (node (lf 368657) (lf 69827243532351) (lf 368657) (lf 368657)) (node (lf 88858040197222780681601030) (lf 16107044869) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17248542897) (lf 69825364418591)) (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 16107315312) (lf 11879686315) (lf 11879686315)) (lf 15638077639) (lf 57731139018789)) (node (node (lf 7969714099905612644488) (lf 3359035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 16644522042) (lf 12550824099) (lf 12550824099)) (lf 62128917192781) (lf 9150666052579048063144)) (node (node (lf 10625473221738958618640) (lf 3539303) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276715) (lf 999917328870719638) (lf 17114718383))) (node (node (node (lf 1679533) (lf 140203706269886) (lf 1679533) (lf 1679533)) (node (lf 8486322024707362447494) (lf 12080701492) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 5570617411) (lf 140202699579599)) (node (node (lf 7822122132367603810436) (lf 3424537) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 1044953874766004360) (lf 1062975421309026468)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995749) (lf 131955757547606) (lf 103915996995749) (lf 103915996995749)) (lf 5704933395) (lf 68727060930661)) (node (node (lf 6644097059) (lf 3252619) (lf 6644097059) (lf 6644097059)) (lf 11658900734477227884572) (lf 136903762026649) (lf 132507192107217)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 6510305357)) (node (node (lf 139273) (lf 9482770506747171700960) (lf 139273) (lf 139273)) (node (lf 792726454291169416) (lf 2031751) (lf 792726454291169416) (lf 792726454291169416)) (lf 117111747289283) (lf 1013431976446263456)) (node (node (lf 118208171548823) (lf 3457321) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914795126800) (lf 116560312827956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 893005) (lf 1071984270166769830)) (node (node (lf 12684861595) (lf 3473751) (lf 12684861595) (lf 12684861595)) (node (lf 100617327796375) (lf 138553766936676) (lf 100617327796375) (lf 100617327796375)) (lf 46734814781461) (lf 132507057823917))) (node (node (node (lf 319495) (lf 8523833435) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 14227767301) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325151) (lf 53332690034775)) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 12550791339) (lf 14228267092) (lf 12550791339) (lf 12550791339)) (lf 14430101703) (lf 1892579)) (node (node (lf 10330320810210796666888) (lf 3506485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (lf 14027448519) (lf 136904835915945)) (node (node (lf 12819112095) (lf 3162467) (lf 12819112095) (lf 12819112095)) (lf 33539064487963) (lf 1540282755446358086) (lf 17114734831))) (node (node (node (lf 368669) (lf 1720444884831944766) (lf 368669) (lf 368669)) (node (lf 100616656707747) (lf 16912449541) (lf 100616656707747) (lf 100616656707747)) (lf 17248428193) (lf 140202833862875)) (node (node (lf 83418980732527781374738436) (lf 3490067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686309) (lf 16912621692) (lf 11879686309) (lf 11879686309)) (lf 14564335813) (lf 13134568224772871192612)) (node (node (lf 972865490711117960) (lf 3522875) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 33538930286643) (lf 119860995244116) (lf 33538930286643) (lf 33538930286643)) (lf 15101206735) (lf 15906660523)) (node (node (lf 10805829785) (lf 3309935) (lf 10805829785) (lf 10805829785)) (lf 855787295844221098) (lf 119311441764505) (lf 1974385))) (node (node (node (lf 647185) (lf 17249067261) (lf 647185) (lf 647185)) (node (lf 31338833174565) (lf 12483354682) (lf 31338833174565) (lf 31338833174565)) (lf 14161584323) (lf 9371954918371161194654)) (node (node (lf 30238247673875) (lf 3195163) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 139648178307096) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 61029942616135)) (node (node (lf 120407194820755) (lf 3244363) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366241173652) (lf 123159932829786) (lf 103366241173652) (lf 103366241173652)) (lf 6107586627) (lf 68727060930605)) (node (node (lf 11476967587) (lf 3375485) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 16711884953) (lf 141303419347177))))) (node (node (node (node (node (lf 155655) (lf 9445818464107210014928) (lf 155655) (lf 155655)) (node (lf 15235080355) (lf 3506557) (lf 15235080355) (lf 15235080355)) (lf 139100906021021) (lf 52232909905947)) (node (node (lf 1302673) (lf 17249067249) (lf 1302673) (lf 1302673)) (node (lf 89464347826477860678582308) (lf 14630469639) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14161633475) (lf 6510338129)) (node (node (lf 47830836371475) (lf 3277089) (lf 47830836371475) (lf 47830836371475)) (node (lf 11745452199) (lf 117659019165736) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 61029808136231)) (node (node (lf 981886983818403986) (lf 3162451) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772796951) (lf 138553095848026) (lf 31339772796951) (lf 31339772796951)) (lf 14295916739) (lf 16175177957))) (node (node (node (lf 73733) (lf 15168323762) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 1187973) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672799) (lf 8389353501)) (node (node (lf 1319057) (lf 3227907) (lf 1319057) (lf 1319057)) (node (lf 1400875) (lf 10200743953) (lf 1400875) (lf 1400875)) (lf 15369674949) (lf 1859683)) (node (node (lf 118209782210711) (lf 3309867) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686383) (lf 126455917625396) (lf 16174686383) (lf 16174686383)) (lf 15906513101) (lf 62129454243881)) (node (node (lf 1302559) (lf 3490139) (lf 1302559) (lf 1302559)) (node (lf 104465886920854) (lf 139653412798566) (lf 104465886920854) (lf 104465886920854)) (lf 118761551708356) (lf 9298240007367613317292))) (node (node (node (lf 1630343) (lf 1711436586065690684) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 14630821978) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 69825498701903)) (node (node (lf 12013723795) (lf 3244301) (lf 12013723795) (lf 12013723795)) (node (lf 7315234859) (lf 15033171985) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 1876069)) (node (node (lf 88520954929301) (lf 3473719) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (lf 16040714443) (lf 16712016101)) (node (node (lf 12819095703) (lf 3457381) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 132507192058031))) (node (node (node (lf 1417361) (lf 141304358756543) (lf 1417361) (lf 1417361)) (node (lf 100617059360931) (lf 1105937) (lf 100617059360931) (lf 100617059360931)) (lf 140750240481440) (lf 140202833862863)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906349229) (lf 100065759117336) (lf 15906349229) (lf 15906349229)) (lf 15638143185) (lf 130307766132933)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 16644735060) (lf 33538930286613) (lf 33538930286613)) (lf 132506252353741) (lf 15235375275)) (node (node (lf 15100813465) (lf 3482023) (lf 15100813465) (lf 15100813465)) (lf 1548349) (lf 14564384921) (lf 13577312605488510992432)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (lf 16980091053) (lf 120410684874907)) (node (node (lf 1433735) (lf 141304224686305) (lf 1433735) (lf 1433735)) (node (lf 89464347826477860678565896) (lf 15301640199) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042021443) (lf 141302345490649)) (node (node (lf 84023517438318590189256710) (lf 3162407) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452263) (lf 126455112319016) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 13208364209916567142438)) (node (node (lf 4093878299) (lf 3424597) (lf 4093878299) (lf 4093878299)) (node (lf 34638307680279) (lf 131956428636256) (lf 34638307680279) (lf 34638307680279)) (lf 14430134419) (lf 16980484325))) (node (node (node (lf 1122437) (lf 17181909208) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 8389402701)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 1342097980676988962) (lf 12080021521) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 7896026205551489900678) (lf 3211569) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686377) (lf 139650057355316) (lf 16174686377) (lf 16174686377)) (lf 5436465223) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3342687) (lf 4228112411) (lf 4228112411)) (node (lf 31339772715033) (lf 16913465468) (lf 31339772715033) (lf 31339772715033)) (lf 117112082825364) (lf 62129856897071))) (node (node (node (lf 11342651529) (lf 16980476092) (lf 11342651529) (lf 11342651529)) (node (lf 56628003266595) (lf 15301910628) (lf 56628003266595) (lf 56628003266595)) (lf 12819341473) (lf 69825364451407)) (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 15435874321) (lf 4094009381) (lf 4094009381)) (lf 14564253893) (lf 59930162520133)) (node (node (lf 119307817394327) (lf 3227961) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550856883) (lf 125356808634426) (lf 12550856883) (lf 12550856883)) (lf 8781650092566125297862) (lf 136905372803241)) (node (node (lf 1318945) (lf 3408231) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 999917878962176150) (lf 16040911055))) (node (node (node (lf 1679493) (lf 140754602934462) (lf 1679493) (lf 1679493)) (node (lf 6715398561535624495238) (lf 11274616839) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5570601027) (lf 122610245099679)) (node (node (lf 117110136316053) (lf 3277079) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 1044949476048404616) (lf 1062977070778040516)) (node (node (lf 10404369013426501156891) (lf 3293509) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363446580124630417428) (lf 123159664394326) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5839167571) (lf 129757540335786)) (node (node (lf 2885984291) (lf 3473779) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 123709622493337) (lf 13577312604388730732592)))) (node (node (node (node (lf 1204359) (lf 1007667) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3539327) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 120410617757850)) (node (node (lf 1695919) (lf 17249018097) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 16107044871) (lf 128104984289447) (lf 128104984289447)) (lf 13758931139) (lf 141302345441489)) (node (node (lf 100615582834835) (lf 3375401) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695688745) (lf 139649252048936) (lf 62125695688745) (lf 62125695688745)) (lf 7315529805) (lf 1071984270166999206)) (node (node (lf 499741) (lf 3359063) (lf 499741) (lf 499741)) (node (lf 11437233557518980268054) (lf 126459138850916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1744981) (lf 16980484269))) (node (node (node (lf 1105927) (lf 8523849851) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 12214902838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819292319) (lf 12839366270349736509468)) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 12550774955) (lf 12482723857) (lf 12550774955) (lf 12550774955)) (lf 13893165251) (lf 1876195)) (node (node (lf 31337759301653) (lf 3391797) (lf 31337759301653) (lf 31337759301653)) (node (lf 3959857203) (lf 119858981978166) (lf 3959857203) (lf 3959857203)) (lf 7449731143) (lf 16175145191)) (node (node (lf 6375858207) (lf 3473761) (lf 6375858207) (lf 6375858207)) (lf 1405154423310975000) (lf 52232641470487) (lf 69826438291503))) (node (node (node (lf 630801) (lf 69826438225983) (lf 630801) (lf 630801)) (node (lf 88859811084653856798556166) (lf 16107217008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12685025441) (lf 105784551419033653416149022)) (node (node (lf 29139004497941) (lf 3293455) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 2031633) (lf 11611234469) (lf 11611234469)) (lf 14027382921) (lf 13134568226422340206660)) (node (node (lf 972865490711134356) (lf 3391803) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 12550824083) (lf 138550948364346) (lf 12550824083) (lf 12550824083)) (lf 12396644407632502292496) (lf 16040960227)) (node (node (lf 10625756950164884652048) (lf 3178857) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911276699) (lf 123709622509781) (lf 140203773452495))) (node (node (node (lf 918828892453732484) (lf 141304359002361) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486322024707295297670) (lf 12214255623) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644359235) (lf 140202699579551)) (node (node (lf 7822230218758660702340) (lf 3473689) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468971) (lf 131951596797976) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 16644751446) (lf 99517816152213) (lf 99517816152213)) (lf 6107619411) (lf 62129722662989)) (node (node (lf 6644129827) (lf 3449251) (lf 6644129827) (lf 6644129827)) (lf 12685107381) (lf 16711950553) (lf 132507192107185)))) (node (node (node (node (lf 1597587) (lf 1666398938913718322) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 1106053) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216705591) (lf 8389402715)) (node (node (lf 270353) (lf 3162371) (lf 270353) (lf 270353)) (node (lf 1044931881915957412) (lf 16912449543) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 125907840311491) (lf 1153045214564909216)) (node (node (lf 118209782161559) (lf 3522857) (lf 118209782161559) (lf 118209782161559)) (node (lf 11216124826914660876304) (lf 117659824472116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 10805813397) (lf 3490135) (lf 10805813397) (lf 10805813397)) (node (lf 105015642742935) (lf 139653278580836) (lf 105015642742935) (lf 105015642742935)) (lf 5704818709) (lf 139104396091597))) (node (node (node (lf 581639) (lf 8523833403) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 14228168788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309487) (lf 69825498701915)) (node (node (lf 10403094675) (lf 3211529) (lf 10403094675) (lf 10403094675)) (node (lf 12550758563) (lf 14362001425) (lf 12550758563) (lf 12550758563)) (lf 15503843527) (lf 15504007363)) (node (node (lf 10330428900450345598996) (lf 3522869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3691405347) (lf 131953610063926) (lf 3691405347) (lf 3691405347)) (lf 14966989007) (lf 15638257833)) (node (node (lf 14966595743) (lf 3195235) (lf 14966595743) (lf 14966595743)) (lf 33539064422427) (lf 1540282755446358038) (lf 16175194319))) (node (node (node (lf 630813) (lf 1720444884026638398) (lf 630813) (lf 630813)) (node (lf 127004935774371) (lf 16912523388) (lf 127004935774371) (lf 127004935774371)) (lf 104466222547104) (lf 123710025195679)) (node (node (lf 86321931657363) (lf 3522835) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 17046683665) (lf 12685025453) (lf 12685025453)) (lf 15638077637) (lf 13134568226422339960868)) (node (node (lf 1269787) (lf 3178813) (lf 1269787) (lf 1269787)) (node (lf 31339638579237) (lf 123159530176596) (lf 31339638579237) (lf 31339638579237)) (lf 16174948559) (lf 15906463915)) (node (node (lf 123705863954585) (lf 3375473) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221082) (lf 15101272279) (lf 62129856946281))) (node (node (node (lf 385055) (lf 141304358969585) (lf 385055) (lf 385055)) (node (lf 31339370061863) (lf 14227767303) (lf 31339370061863) (lf 31339370061863)) (lf 15235326147) (lf 9371954918371161129118)) (node (node (lf 47830433718291) (lf 3244315) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 98967321215016) (lf 11879702699) (lf 11879702699)) (lf 13893214411) (lf 61029942616103)) (node (node (lf 120409073901723) (lf 3342667) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517749035156) (lf 125358956118106) (lf 99517749035156) (lf 99517749035156)) (lf 6107586579) (lf 68726792429645)) (node (node (lf 12013838499) (lf 3391869) (lf 12013838499) (lf 12013838499)) (lf 103916399665325) (lf 9150593986187843240088) (lf 132507057856689))))) (node (node (node (node (node (lf 286739) (lf 9445818464107210014896) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 3539325) (lf 12013887651) (lf 12013887651)) (lf 12685058221) (lf 104576584825607806998102042)) (node (node (lf 1433745) (lf 17249067233) (lf 1433745) (lf 1433745)) (node (lf 89464347790445215167578120) (lf 14630838362) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8338874188302428700867) (lf 6510338081)) (node (node (lf 47832446984211) (lf 3522851) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819226795) (lf 119858042454056) (lf 12819226795) (lf 12819226795)) (lf 13893198019) (lf 13208364209916567371846)) (node (node (lf 981886983952621714) (lf 3342675) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638441930775) (lf 139652607492186) (lf 34638441930775) (lf 34638441930775)) (lf 14295916691) (lf 16980517101))) (node (node (node (lf 172037) (lf 141303956185305) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 10200743941) (lf 99517413499043) (lf 99517413499043)) (lf 11732412989545260630046) (lf 6510256205)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (node (lf 32438747504683) (lf 10201735192) (lf 32438747504683) (lf 32438747504683)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 3457325) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879686313) (lf 131953475846196) (lf 11879686313) (lf 11879686313)) (lf 15906480325) (lf 62129454227497)) (node (node (lf 4228128799) (lf 3277149) (lf 4228128799) (lf 4228128799)) (node (lf 855784546461073558) (lf 16644964464) (lf 855784546461073558) (lf 855784546461073558)) (lf 972894631594852500) (lf 1957999))) (node (node (node (lf 1122313) (lf 17181941996) (lf 1122313) (lf 1122313)) (node (lf 30239724216359) (lf 15033171973) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 69825498701855)) (node (node (lf 14161207443) (lf 3260685) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 15033573472) (lf 3288703013) (lf 3288703013)) (lf 127008023109831) (lf 59930430972003)) (node (node (lf 84122774184073) (lf 3506487) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (lf 14966972615) (lf 136904835899561)) (node (node (lf 14966579351) (lf 3506533) (lf 14966579351) (lf 14966579351)) (lf 94905178115550791936065562) (lf 118211661586583) (lf 140203907735759))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 127005338427555) (lf 1187975) (lf 127005338427555) (lf 127005338427555)) (lf 140750106263712) (lf 140202833862815)) (node (node (lf 117110136283283) (lf 3162391) (lf 117110136283283) (lf 117110136283283)) (node (lf 8707709976289488486564) (lf 102264782405656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638077577) (lf 130307766132901)) (node (node (lf 50031738707987) (lf 3178821) (lf 50031738707987) (lf 50031738707987)) (node (lf 93089501971846011145191444) (lf 138552693194836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16175079633) (lf 130857723248842)) (node (node (lf 8264866511433774596240) (lf 3359091) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504365) (lf 136903762043033) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1204357) (lf 9445818463007429755056) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 3441023) (lf 29139809902627) (lf 29139809902627)) (lf 16980091037) (lf 122060489244874)) (node (node (lf 1695879) (lf 17249050865) (lf 1695879) (lf 1695879)) (node (lf 97318121824421) (lf 15301927012) (lf 97318121824421) (lf 97318121824421)) (lf 55531042086981) (lf 141302345490641)) (node (node (lf 84023517546404981246148614) (lf 3211559) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 237595) (lf 3473749) (lf 237595) (lf 237595)) (node (lf 34638307581975) (lf 16644833376) (lf 34638307581975) (lf 34638307581975)) (lf 14698569923) (lf 15906676941))) (node (node (node (lf 1220741) (lf 16712007896) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 12819325087) (lf 8389402653)) (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (node (lf 1342104577880981547) (lf 12080783412) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 7896026205551422750854) (lf 3244337) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 102266795671606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6376005711) (lf 15638257893)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 17047683198) (lf 31339638497305) (lf 31339638497305)) (lf 118761551593620) (lf 69826572574799))) (node (node (node (lf 6198790635083801870468) (lf 140754468831420) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540137507) (lf 15435874309) (lf 56628540137507) (lf 56628540137507)) (lf 17248542909) (lf 69825364451359)) (node (node (lf 29138736029715) (lf 3211535) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 15436226662) (lf 7315234853) (lf 7315234853)) (lf 15637995717) (lf 59930162520101)) (node (node (lf 119307817394325) (lf 3277113) (lf 119307817394325) (lf 119307817394325)) (node (lf 12282388643) (lf 126456320278586) (lf 12282388643) (lf 12282388643)) (lf 1712209) (lf 16175145129)) (node (node (lf 53328528793625) (lf 3424615) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648923) (lf 972895731106496662) (lf 16040911023))) (node (node (node (lf 1417373) (lf 1153061708313116862) (lf 1417373) (lf 1417373)) (node (lf 8486285992611741450374) (lf 11275395112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644342851) (lf 140202699612367)) (node (node (lf 117110136348821) (lf 3375385) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 1044953874094915720) (lf 1062977070778040484)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 125358687682646) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6107603027) (lf 130857051963562)) (node (node (lf 6644080675) (lf 3506547) (lf 6644080675) (lf 6644080675)) (lf 68723570810925) (lf 16711885013) (lf 132507192107241)))) (node (node (node (node (lf 1335431) (lf 811091) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 57349) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 999919527894007962)) (node (node (lf 927837191354318982) (lf 17249018081) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318121808009) (lf 16107233392) (lf 97318121808009) (lf 97318121808009)) (lf 14295802051) (lf 123709622460577)) (node (node (lf 118207768879251) (lf 3408169) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 100067638165556) (lf 62125695672361) (lf 62125695672361)) (lf 630853) (lf 8781695141208057757862)) (node (node (lf 10805813403) (lf 3408215) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579116744491030) (lf 131956697071716) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5704933445) (lf 139104396091621))) (node (node (node (lf 73735) (lf 8389615707) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325175) (lf 12839492371139302883356)) (node (node (lf 5570256915) (lf 3547567) (lf 5570256915) (lf 5570256915)) (node (lf 102816082649251) (lf 12483436602) (lf 102816082649251) (lf 102816082649251)) (lf 14430036163) (lf 15369789635)) (node (node (lf 18143619768329) (lf 3424565) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557187619) (lf 123157516910646) (lf 3557187619) (lf 3557187619)) (lf 7449862223) (lf 132506789404841)) (node (node (lf 10805829787) (lf 3490145) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 47834326425623) (lf 13503521126143398363182))) (node (node (node (lf 237573) (lf 1720444884832075870) (lf 237573) (lf 237573)) (node (lf 88859811120685952352403462) (lf 2031621) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17248526513) (lf 123710025195735)) (node (node (lf 46732801155093) (lf 3326223) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 2031761) (lf 12684992683) (lf 12684992683)) (lf 15638143175) (lf 13134568226422340206628)) (node (node (lf 972861642219094152) (lf 3440955) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6863008549520194945170) (lf 139650460008506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12396716465226540220432) (lf 16040960203)) (node (node (lf 10805829789) (lf 3309933) (lf 10805829789) (lf 10805829789)) (lf 105015911211163) (lf 14564384981) (lf 140203773452463))) (node (node (node (lf 253969) (lf 141304359002353) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 12214919222) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 9371954918371161194702)) (node (node (lf 7822230220957683957892) (lf 3490073) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 16644243480) (lf 4228243495) (lf 4228243495)) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 138552827412566) (lf 103915996881045) (lf 103915996881045)) (lf 5839151171) (lf 62129722662957)) (node (node (lf 87650737709102135901454371) (lf 3187075) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12685107373) (lf 15101272217) (lf 141303419363561)))) (node (node (node (node (lf 1597603) (lf 1859795) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 139269) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 6510305309)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (node (lf 1044928033423917192) (lf 16912539772) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 125908377182403) (lf 1153045214564843680)) (node (node (lf 100615985488019) (lf 3162411) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (lf 13758980293) (lf 1908841)) (node (node (lf 12684894365) (lf 3539287) (lf 12684894365) (lf 12684894365)) (node (lf 104465887019174) (lf 131956831289446) (lf 104465887019174) (lf 104465887019174)) (lf 1531270608053633044) (lf 139104396091565))) (node (node (node (lf 1122439) (lf 8255135803) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 14362001413) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 53332690001999)) (node (node (lf 12013707411) (lf 3227913) (lf 12013707411) (lf 12013707411)) (node (lf 837765199746654370) (lf 14362484822) (lf 837765199746654370) (lf 837765199746654370)) (lf 15503909063) (lf 15504007331)) (node (node (lf 10330428896601853558792) (lf 3359031) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3691405331) (lf 16644489270) (lf 3691405331) (lf 3691405331)) (lf 16040730831) (lf 136905372803301)) (node (node (lf 10671579287) (lf 3375461) (lf 10671579287) (lf 10671579287)) (lf 67624193450011) (lf 1540278906820018198) (lf 16175194287))) (node (node (node (lf 630829) (lf 14093884496544365527102) (lf 630829) (lf 630829)) (node (lf 100617059377319) (lf 17046683653) (lf 100617059377319) (lf 100617059377319)) (lf 140750240579760) (lf 123710025162959)) (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906250925) (lf 17046839422) (lf 15906250925) (lf 15906250925)) (lf 15638143173) (lf 130307766132963)) (node (node (lf 32437539397651) (lf 3277117) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339638579221) (lf 125358553464916) (lf 31339638579221) (lf 31339638579221)) (lf 132506252353743) (lf 16040878283)) (node (node (lf 15100813471) (lf 3408241) (lf 15100813471) (lf 15100813471)) (lf 855787295844155546) (lf 136904298930391) (lf 62129856913457))) (node (node (node (lf 647199) (lf 141304358969569) (lf 647199) (lf 647199)) (node (lf 31339370061861) (lf 14228185172) (lf 31339370061861) (lf 31339370061861)) (lf 13624729795) (lf 9371954918370892693662)) (node (node (lf 30238650343447) (lf 3277083) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 100066832859176) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 57731273252903)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 126458467762266) (lf 846776247694688404) (lf 846776247694688404)) (lf 102157552558725185994768402) (lf 68726792429613)) (node (node (lf 15235063971) (lf 3416479) (lf 15235063971) (lf 15235063971)) (lf 103916399665309) (lf 1794139) (lf 141303419347153))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c46788a311f605a419a8c6306ce31ce1e18c719172254a637c52b18d931ae1a68c6b074d31b65108a19074a10d4219809698d7288450c843f087a025a62dc87b108d3126155823f027206ac07c8057005200940008a17189228cc08888e911d6228c45388fb11a205a40b5883f14ae310c5178c69126a22bc48b8c5b051931a619a8c678052009c1b64c5b847e310c5178335143e285c175808318c60d9c45c8c5b18cb105c1d24c63862607341f283eb14b6222c2334c5b862607344a98a0907860f9462d846698c312fc6254c5f8e82317625284f298b7220444a8a5f14a61ebc42c4c4981f208fc6244c598f1a212262ac5ef1051314e25785bb0a6e1c1a627c99913ea283a4bac8951055248e25f8718878323441dec9f312e90aae0d582f105560ef41e0823f027203e402c8057143e000c0008a17124605ac6278a3318a628fc62a8367117226543248c51810631444674c57894a1bca324c5750c9212bc2dd43678052009c4998367188628ba62ac2f100b2000c50b825718a2243a629c2f100b2000c0008a170b6204444748c51914624841564c4f847e03e40818c498496312452b4c4d8ade167a625c5810bae173a624ca3f188f30fc5274c458816119a491c2f100b2000c454c8ff1152248c1564c43868a0e8a620c893105130fe25f87390bc61c6440f85ce978312fc39c85e317810aae02c8057000600040b482ab11fe30f64ec892298770cd41f5836898731ab42bb881c986f282c4e54c358d4e1b5a619c7790ef60182618c5810bb21732617c6f10dde149c3cd8074984f15246134c2d857a1dba615c7b90edd30a62a28c27861e025a612c50b057a0082611c5210c2930865058914983f148442343cf90460f3c3084c0f888a110c04b4c098d7220925fcc109020e2f325f9caef01ae2c824e8c9e513a12fbe5f78c0917252fbe5fc8bef05760af45638a8b149220ec5f98b7b0a1614245f88021012e05fc1aa8c1c981310c45f78bf9181e2e443b18c08981f2fbc15e8a8b149220dc5bd8bf1181d30761ee81c90c21303e5fc8bef05760af45638a8b149220d441b8b9316f6142c6028021181705fc3084bf997de0af45458a4917f2302c4118bf116f620ec5c98c0f08620f7260dc8b3138930660818392982f092c1c84c118bf62bba607ca4915162fbc15e8c0b17e22dec41b8b91181e20ec5c983d71811303e5248a8b17de0af46058bf116f620dc5c8883b17262fe46074c0b97de0aec5638a8b1492302c6088b93106a20ec5c88b7b02fa05fc0bb809717c62f6c60ac7671827152c3074c1197de0aec5638a8b18222e4441b8b7b180a183a608cbf9181b21ec4254c0b97de2fe4605861716f620ec5c98837181a2e42607c75910f62122606cc0d109a1d644394c0d87a621343ad882498172fe430a8b7b107620dc5c98b91181621944254c0b97de18545bd883717222fe441d8b93180e302643d886a980f1d64430884897f32fbc15d82bd158e2a2c52483d117f22e4c1fd8b91106e2dec5f88617180b19c43378096980722bc49a836a97ff1aec4124bfd9146034c450800c97bf003410d8bde97f32fbc1e882bd1516292441d8b7b0c2a2fc62c8858f00412fbe5f78bf1103e2fe45fe8b93107618545bd4bfd97f22fbc5f8882107c20f8c40f8ac715162924222844317da025c3b58c01172220dc5bd866f0c2d2fe65f78bf110420f841f18ac7151629245f98b93088a110c04b84fd0a122ff25f8cbef158e2a2c5248bf11726300c5f6876f17fe0f841ef835306aa2fe40104bff95162b1c5f88b9318062fb43b7876917de29246008bff172220dc5bd8509012e110c5fa83e298072fc45c98bef158e2a2c524844507be0f8c411835306aa00845ff876d18022e4441b8b7b0ce2185a600c40517b52ffe5638a490a1614045fecb7b106e2e44202840300e92fc65f78ac71516292441a883b17222dec5f8850b17e60f845fac35306aa00825f9c835172210145f94bf18eda2f6c20283e1104618525f7cac7151629245f7819b17ea05f40bf8be317f62fb45c9883517e62e445ed8bf097f71da43b782e50a4201d25facbf517df2fbc0bf835516f60f6c41d843117252fde2f285ce97df2e3c5248a8b17c62fdc1a9802117f62b1c5458a4902fa05dc5f2850b17b61dbc5c8883517dd2fde5248a8b17c62b1c1ed81c117ee1da43b7852117f200845fd81770a1201d404b82e30616082a5fdcb7b107620dc5c98b9110ea212a5fccac71516142c2838b7b012e20ec2218b9297ef07045638a8b14920c3c04b87d10a8a2e4c5f8883510762e445bd817717b52fd65bd883707f62e425f9cac7149220d441d8b9116f6100c281807497e32b1c5458a490eda1dac36086c3004205fc0bc8b7b10762fbe5c98bed8fa61f4404b4beb919e2fa60308be79146230a44ec89d00192f96360850b0ed92f8e36086c300412f860068bdf80c222744fb88c097bb282c49f4bdb8f2a1e4c03a4bd98a1219bc3074bd7868e0fd41ee4bd590422ee25e9c41d10b12f4625f85ca979f14142434bcd849e09445e5c00d010622844fc88ce9793228c5e3c8cf01052f164588a00978711f423c8766978313c427785230ad12efe2c5858d00412ef612e8718977704742e74bb984c61c625dbc0ed0b552ed65cc8ba10e422e9a5d9c02f017a06640c0808500e9) (ReplayFast.packedGroup 6 0x297c41a883b0846296c521808307f6162429583dd07be0d5415d8c25012e19b430b4bed871a28fc0018139039a057407c8a21143230845f68a5f107a20ec51b8a43085e10b42c48097194b19a4626c5090c2d2fb65108a19086210e421d8a37012e20e43398a5b10f62fb44344c21980e297c41e8835146e296c5eb83fb145e0f74652834d1465301e6108a43107e20dc51b8a5b07f621ec1ef886d180e21aa5e0c49b0b49217e3d18074871b217c20b8a3f027206ac07c80570052009c0008a1714ae0e345198111192a23a41d08a2f11460cc44118c6906da23ec49d816b116a26446268a3b0bb2264e25b85ce871b105c00181390356057409880f91442286402c8057143e00a401380250046000450b838d1326293c6598a5f083a108c51b816917ae23e447d8a2f113e228c1b689011256233c499893503aa020c45c88af0d0614ac3228a09122e33046548a2b009e0a0c18d87db1781330644a88570f5e294a659c1cd1842290c65f8a2b110232cc41689170bb222bc51d898b189932fe4408ca98e7620aa4c9c41702ba015c50f8029004e000450b899314be10742118a3702d223e447d889f1146240446781d501061ecc3228bd7145e0db449988b91412215a4c9c1cd110230845218649145622040148025105a32a42ec82891476247462688b7132532d647d89f911d1323e31c88569843288450c866b03962fb44394c0f93fe27f2453c8971051217e51f8a57000604e40d5815d01f2015c0008a17181e28cc08888e711d223ac44f88a3114e240449588fb11a205a442f816a90e31764417485f80b2015c50f8029004e00946478a2b1842293c0ea887114be18f465a8a2f066a0db44998935117222bc504891710be0a0c14487df05de0c6a65ac87114be288450c8a1f005200940118a17188632541358269086a2efc04b852b098e020c2e785d9147631344c4898b117222bc504891710be0bbc1414871910210dc1d083a5104609ac4384c21945604c402c8a1f0052009c01286f7196a297c6108a470c7a32f4517833506da24cc49a88b9115e282448b885f05061ea43da831a997b2864011834518863254185826f003607e41bc837d0812113c0798cbb8bb220b2610c5df00520094417882d0e3e32ec1448c21141132d60e68a19110210dc1d083a508ca0d3c17f826e991f323c52782630e760e8c63484c517a9323e02b8a1f0052009c50b8cb514be075431e8cbd145e0cd41b689331172282442f87b3191d32f65108a19143e008c50b8c43192a097c12d8435177e025c29580830f6a217c50488b91312313451d8c310bb2151c2e74c4d8056009c6264cbb912621643d48a52996b07344408437074a32b623282951055322e2ec8828981f32145158cad149e303c52f8cb50722206440d8c8b005600a401380250512245c457898b1382167c36c8a3b1496176465cc72d105d32de31c885a996b00a4012893f128622e44588915141e0a0c144871f10b21f7c415889514a5303e6528a2f1442286401580271966245448b88b9115e24fc4c5839110360cec2cf8a37147630c43398c0f17ad32ce014802505121c7c658c881105532b6656871f0e4a294c2f18caf912a20a2656c02b0052009c0128289122a245c45c88af127e272c4c583911032206c385859f095628ec2ec8cab8b02173a654c71f0e4a294c43e8ca78bc620a2652c029004e0ccc1b6839119472f744994ca188622f5a64fc9c10e12327645789cc99371d444174c998ea220a264bc6390b9932561a283a0992319b42e94c87865a119a438ca21143221c43398675012d21c65108a190ba6131c3888097087621c2155c5830c21000e07c81ab02720aac6438103146628ac11f815d1442286452b8c4307460e94517833110460d346348417146e324464a8a4f000620f441f8a5f1486111c602850b0c2d3256634873b192712e45ea4c9187d6296c488c88b0c931d44415400380ae287c01480270006000450b8371126622e44a9899507860bc4129890f1222228c45388fb11a205ac3248082991f1ed40414c8d916e24f2645c71f18ed32262068074990f28fc1558a2b14ae32163a88c76990722d44c84c81911620b263fc6d918fb167c63dc9c513ca263a63ac881111631d263cc9ff131531de2f1882e98df306c49c4c6394162822454c8a902d5311e35386d886cf227c48f82ac855708fc09c80f905560d9c38f8c47020628cc52b8c6f18c531d652f883514b531be1d1882b069a222c51b883914b5318e11f8c63146e0d341d14c6398c624cc45c8953188628bc19a83a5082e31ba634ca1900460d441a7802098cb27cc4884c4786ce1c7c155823f027206ac07c8057143e000450b8a3f14ae311c5198111188623a44758a2f1146229c47d88d102d205ac19a8c69107e24cc45c895318ca020c17b8c6f87860fac52d8c6b911620aa632ca33047e31ba623c23f14ae03e41258c4698931ee438a4367855608fc09c81ab01f2015c50f8029004e00940008a171892040c5198a57188628bc1b3828d122a245c45c88af141224d46318a3702d20d3463588fb074e14ac45184170882233c52f808305f2216440a836c98c7310c6348a2e86cf28cc11f8057143e000450b82eb06ce31bc04188cf114623ec0b4883f02d50d9e11f8a3318ca0bac6218a2f00ae287c0008a1718de)) (q (ReplayFast.packedGroup 6 0x293c1c786a70f52327c6344cdf986e26fa65eccbd149d334e38f87470e76292c5278c6919831ea44e288591166284265ecc691495109e04184271967234c4ec8960980b1e1c42349ad8d6a2092001c00314ad14c63c286ee8a5f14bc2984991868e0fd41bc48d7865a117245ac5d70b9922c64d688ad810622b446b400381f232f40818a33000631d44588a2f198228cc4588a2f18ea205445a48b1992a331c21b8cd2800703e465e81031466000c4588cf492a7105c679491b87d60f12458c8b1112e222c5238a5b0c523392458c82f0e3e22c451783af1456225c44088950e761d1c5238a5f14a6293c5258641122b1ea46348c0510ad22c64178a19192a310c1a2830b1936113c1bc81f90e7209ba001c0f9197a040c5198003116224545178cc7146e0cd445ac029004e0db449d88b5132232ca48accbd020628cc07c8003116204c448d48b1916222e644b8a46916328cc4458881198e296c52f8a370c8222c45178c951886105c11f8cf3141222e448a8933131226fc66f48b180520cd41f58c3b126624dc45c88b112a6282450083c5078e215c4228417054a1e9c3b883a119ff20843b44cbd947e33fc65e4cef8b1233ba65eca3f01f2287c2f1882f02621ce43a88a2b075a0ebc5198cbd145d287e51f85e3143d33ae49b83c51162255a50fc82d147e178c51f80f9112e222c5238a5b19d62254529888114be30c42c085cf0a8e18e425f8a1f149d34163a2882e9a0710044264c6d82fe0f8a61fc79900e92476205884a916f22dc48e4a1f8f52215c50488b9122a31b45198c3f143e20ba636cc6d105e08fc50f4d018f66215a48cc9f51231301663189be800703e40ae80031a02040c6028a329a03295c0018a3f19ff31d466dc5e31059000e0018a5698d300ac0148c469317129437643bb8f3a203a1dcc799101d015e3ce898a8007000c02b81031466057407c83bb082e32545178cc7074228dc4118c6919b60ee467a88a299b7225c4458cdb148d23d65e289368777015c0818a33000603e41dd88f514be220467a48f581f2000c02b810314660eec47a8cf499fb1ea4353870699f71a9c3854cf58262246c5178cc1875e1924515491b868a310c64a882d086620ac3a8891b0e72293a48dca1900461bdc137801b03f20de41be84090bde03ca47ac02b0052225c4458895148e296c529864110b6282445c89bf0c5228ec2f7882f0e3e1d1452587730db922be35387a90e421c221ddc025004e050c47a88b3123623bc45c8a0919ea330451788a311e222bc49a8029198e28dc1dd836c998f10ac6634cf984c61c52660cc43047e330267bc34d08820f7267ac8971102291c52f8cf38c82216a661c4bf0e2523ee63189ae914700a4013802502860dc41c4c8cf11e1015e52b80570356000450b83890706044447488a311f605ac6618a3e99e30c2c04b4cc3998620b42ef85d9148e186451d4cc3912e222c523861d14b510362558706871328fc00181ab14660e241c3838f081a330c52b4cd78d1614c629888569987009c012814311ea22cc48d8cc1943e20aa4aec95d07e5287e01480250e3e1d44661440d881a295a467c9ff1269103602b8a1f004e00940008a17112e22045238a5f084610740b488fb1146233c04186451982282445c88ef02850e2607c8389081a335c52b4cef8cae173266bc5e319ad10361c4800302ba03e420683ad1456192452b49c193fe2702206c027004a050c47788b9127e0e44199833b145e28dc2068ca114bd262e3cf80748713000c0d58027004a262c1c4814311de22e45048cf1148e33bc02b8a1f0002285c42d88590c8a18f417c838c99e3225c52b4c3f987e20ba4c5c00301f2262c677ca5f1102295a676c9b911ed262e20683ad1456295c44b888b148e296c4c58ceb8c5228ea4c5c5d9193510360158027004a050c47788f1117222bc49f8a0913161032674c74b1051339e25085a499af20a461fc23f187e335a47cc9f711f1335e5278751049628aa29bc85b0a6e2162206c85b072218e440d8a570b3e30c451d438d810605ac467813993f223ea001c15d01f204e4001838d020628cc2068c05980a10dc2158cd394be20f451b4c05980a296c41c8cc7146d30165108a19199628dc41e883f14be290c43d886b10da1f4c6024ccb869a335a206ca33039a334c523840d082e10dc219842b14be28dc3208a571996296c42d8a09117224544998989137e337c659ccb3105a33962f78a3a99bf10ac51b8895089e294c0148025187632cc5178a3b068a310c1bc8cdf14560a24671c71f19c317bc4174cdf8052098c1188a4f149633763b987211869332e014802719ba28bc19a836d199624ca66ec88b10562884011840b068a310c1bc846703f20a4c16d832f0e7e08da206ca471466057452b83a1074a208c1a78c69081a336e52d861d148633662858614881b288450c888b08c21194415840d05fe0a54197873304dd335e1fd83dc99ab1eec4354cd394ae334644b8c24999f16ec29a8856999b1ebc42b4ccb9172282442d4cc98cb214243094cc7869a0e82662c5eb1059330e1448a2a996700ac0138bec984b17d44164c2184621d243774c078fa221a25f6c56d0b3d0efe459891a871b07340d5815d01f2288450c8057143e008c0008a17147e0e345f68417077e28dc0b488fb1146233c4748111180e) (q (ReplayFast.packedGroup 6 0x266435b85bd17e2394a656cbbf16b20d346638b65157629fc1cf825f1caa2da41318b61047e03e46568d99912a225c71f8b6316ba283c3d4864113ea26644e785bd102e1c224e5cd9913953966232845f033e079a72ac8811ca9395e4d68b5e97c7141c2434bbf94fe0d341cf8cc7024628f412d8bbf17c53956435886d0a96071c04b4e538aea2d6a728c8990ace2032727c49909dd39363f28845181e277a725c4a30dd9392611f80f90749391e1f183db03362fea61fc0831c3222ea3cdc79b187d25c64fb89709c8b1f2c5b04e438dae1b7435484909c831a9c3d487089c7f2254445889711022d8c5b38b5d16d220d46a28cf30f52105c5b08e3d84c60e7a71dc33b083a0f1271cc269074d38de2c1884b055638d630782e50336307c03a4e338d6638c625e87189c5f1094329885a9a8f1afc6a3463f8c7e1a2c29685ba9c5b113c1cf4e2b86fa0de40d080f29c5310d408c83a09c4f1d3441549e993d22072712c2250ddd33c60218cf09c4700bc01985aa9c43178c674438987120daa70fc33506662cba70ec5810bb216a2637c21918de361a70dca9b012d38664fb88cc98df31bc1b44e178bde2e0a66fc70719be1b526b0c81d1ac216ea70ac02f006616b2709c7cb086221ca708c0830216234c4ec88ec9c1f0cd41b44c7b98f61b62706c441074d382e43a88689c1321f44144ddf8e96377a6a2c8351a89381e39086d49c0b0d141bd4e038f9637e262ec5ef18b926364fa898c9c030f644124dff93ea270a5f8cbf1104923ce4fa88f29bfb22044364dfb910220b26fcc88110d137de44a882c9b0b1a9c3918d849b67175c6d94df592ca25226f9c76507c535ee3d48d7a9be3021403180c9819206026f7c589104937b61a688249bd71e9c3b44d39944a299c69c88249bd30cc45ff4de781860f725f1cbe31049379610c836c9bc716ec3838de193a2266a6efc0a90146299c04484f109e6125c2644d91814e02946c84d518152029c6a84ddd8e4233f46b6885a9bb7097438a4dd9868a20926ebc7a710b137561a389ac9ba71cb438a4dd1912e2b5a62ec7450152028c62e4dcf94221fac6e6c9e513c5372e1a388249b930d2c4124dc78e82262a6e2c5810b95370e35982310e621bc26e0cd630725164e00d801f0b2536fe5ee89889b7b0e4c5fc839091a323440414dbb8f7621ba6dcc7cb10d135463d38d509b6f020c46989d9120a074a6dac87b1a2126de4dc89b69b6716045e84db191022b5a6d7c8230a162f941ec86169b5b0af41f14dab8bde20b26d4c7710ddd34d644080a7014a34d26d3c0a7014a117443284669b4b160c4124da18152029c6d04da38ee21eec4054da18f7620326cfc7a910ad367664683689b3728246ccca0b13b9365e3ec87669b2b1c7c4174d93868e0f726c8c41708c9363e1a683da9b1303346c44d8d81ce0dfa6c5c11d1955362624485aa9b0f086461a4d079a0e24fa6c2c2190db1360e3b083e29b03179c4164d7f8e6620326bec2790fc935ee35d8ace9af31dc436a43c18782020a6bbc0d706d935d61258708993b092c40e8709193a27a26b9c3911ae3283c6b7c9f5128535b65078d6b93ea273a6b4c7391051359e3c388489acb04740ac4c45814e02946224d63933a26e44a34d61932e27fc4f44d5f890611f42764d5d8152028c0448a6700ce289426484a909d9356e1a28d598d6620926abc219188d35563e5886a9aa7040c2de4d4d9a9a0daa6a8c7871015353e65183929a9b26544994d4b8b2206020e7c1cf0d153526134871c9a8f09a438c4d458c82215a6a1c33b07252f165e289c29a830d141bc4d3f8aee227269ec771109934ee2b8857317c134e61a4834b004122864fc88a097d72fac0414d3781aa0daa5f6c0d717d931f639e8712918323040304bc98862118a461cbc91185227e63e86d4913b227c44e4d35886e1192699c0d706d532962c48ca49a6302dc0b54d2f88f2147c2544d2d83f20df23cec88f0f3934ae35387b917410ee62b283b89a5303140934d2784c60a82644c40f1911349629285230dd9348e13387149a4334843d088469a43217c4234d1f83c61a7268ec86910da10ec6134d1b8e4a12fc5d04d198bc617d45b647a3908e1e843d18d188f3f1acc378479d908e1e7c3ce8d1980ea345e207884a9a2b18f45c14d138b9a13442e94d11886e21b2687c5f70d413436205837a9a1712f43894cab8bb632aa669c7b90e25330624c86f0997b088c64fc259053d31d612d83a2946f208c1d04a1783ca05624e2c7710dd9252e25285ae922b107467948b9847e1c52000ca570006289c50f800118ea295a459c6bb0e25000652b8cd31172295c00080f90052009c685888b1102225452d8a5f14a624545198cc7146e0cd41f5836f127222cc4e28cbc922b0ea464f8a2a8763318c4fd410f8bce20ba000ca571a16000444b8881112a291c52f8a530c822452000ca571172342c0018001142e330408783b111ce27dc4a54cc1912a294c4408a5f070e1ce465e8cc1149d32f638f87450e7232f2685c003144e34262fd882e9173295c45c8cd2943f17ec41648b994ae287c45c8003144e220444a8a5f14a617ec320882f122b1c7c3a28739149624545274a1f943e295a683ca0b137d33d662785ba99cb27d44cc4cd3905a000c2fd8a26932b282c4ca4c9f8e3e1d1c39d8cd31496) (ReplayFast.packedGroup 6 0x117c1968e608dff2d9414a8b3116c21ca4095871f11022254445889716d22d8c5b38b5d0e422d7c63b8e5516b22c6c3208d45141e27d44a189990dfe20ba736c7590ddd1bfe19985fb15d20eac08185c10dfe0e52732cca916c939865b1812b16c21c845b28bf59c7e2d7a504c4a30f3d27563ae8614926f27d449b48cd832e1182394c7290c922d92394c72916c622545b247298f4e04ac394832108ae39945b487a916c21aec38f8a7f157628f438a87130d1212f425c8e608e532fd41fd8b6702561f741fa8b1b07ca39945b48835108a27ec5058a090f5e1ec414a8b31157229f45b2889716ba39e404188cd13ee275439448b38f1e1d9c28f86ec8e531ea45b2812b0e3e09dc39488b30d8a39b45ac4bf58f4e39945b487a916c21aec095871f14fe2aec51e845d0e2a1c4c13084bd0972025c5fa81b707b93a160e183dc9d07033c09e4e7d8f121e2c03a4c33856a0f6a461c8350f5e1ec46198e79118639f270cce19010530ce41a8e790c5e30ca740c4fd0ecd39fe32d886c9cfb21141f883ef0c5a018273dc2fb05f20e4273cc4251cef191c42d4c33918630ca73ac6bb0e3939ce06a83f106d539c611782b505cd399e0c9836a9cc3025c5fa8e6107b9232603089ab119139860bc80209bcf18745ad4d9b837a11921c7c38f027934263a3882e99ff20d4422496d8d4e2d7a288c46b0a212286450800c8a231f943f183190a2224c424889ab12d92f9e18c806117ce24b2656ccff07b525ae4f9896a91671e9c3d48b61097e22ca651c2ed05d60e424b4c9f912d130fe1fd884882572d940958648987327d44cc85bc938b1d444a4c5fb106124f63a88d08925f02f40cc80f68e0b07ec11d44e1809a0542095c12b052a2cc46568705125e2d7c35a84e116c91a26101820107b5138672a8b1b0e920cb45b1845b06262204445889711ee20bc5b48b6716ba2ba4344893d052e13843784689851e1a243b8893f8d6a1bba49ec749157228ec53e829f041a24fc5b086b30e2a1c643d384cd138a24f249fc3ab0206190441a83330f52351450789f5126e250c4cc89eb06da0e541c985c11872033c21284af179924be382812b052a2cc46568e6116ca0cb45b1845b062609dc440888b112e2da45b38b5d125e1dcc5b088f715d21a2449e87a70d761c5249ecd45126b366c3f2468982060cb45b1831304ee2ae451d8a7d047e0a3c4c88b1b06660eac1ca8945127e27944f186890fd923de02685fb02b11c1614a8b31195a2aec51e8de71caa2c6c47b83e507f60fe41fb8b6700ea128c5b283330e92220444b882f16d22d742fd883515d2040c1d58c3f09b21c1411f8291072a1bd44a087711ccd1c163208333053a08341b4893d126a25944ff899f142a25042e08d45072a1c143d38948987f0ccc15182a1041a08fc1b48ca3072923de14a8b311bce395458d8cad08ba07345b283330e9209dc55c8a3b14fa220444a888b112e20bc5b48b6316ce2d742fd8ae902060eac49f8395047e0a8402384d9028223dc4dc8a131a8a1e9c3d489498e362d8249fc1030c8220d449f8949141625944d788ef142a1a2c0a08d451c5e154402587b1187d379e6568e611bce0f941fa83fb16362d9c7368b649cdf040c5744e6d852a2cc41998b5f110222546848b6916c62ba441a877302060eac4228a0113ea24dc4a18369072a3966106823f0539379e5b2845d16be398414a8b31195a09dc53f8abb147a220444a88971a122da45b18bbf125e2d8472c8de69cd7313c6a94e5988ba2efc72c83df1042208c5fa882f097213843898763090d379e51e82a3054207e41ef8bd7056a08ea5f8c04d09e504ae14a8bf10e9232b45b28a7f0b6220bc2fd812b06aa031c4d64bf197e2115c53f8cad0b620a546f3812b1cc234245b24bf19cc232b42d88e6516d22fc45b24e6987ca399e4ff89fd10892fc65af80f9052a2cc453f8a3d112a222c5b18b67106a1dcc6848ae9025604b400d80c303722f5c22e8b1b07ca0fdc19983ab108a08ec500829d13ea08fc4a18394925f1ea455c8a3b1116225c5b38b5d106a1dcc6a28a0f141a28445f889f513fe27944b589c3139e27f44f189f3186a390442287e5125e094416683189ccb22045b24e638f9621ca730c75116c9397e12786af0e1132ce2b0869a8f571eac3d68083196610a272ec751194d396e15e83da9cb30f745df845c9caf12643764e55846226426f3c3551bcd32b66568b649b3312dc2e54cad990a2d625f8c7a90d4e283c50889f513ca270c4e789e30daa33f43f1851108d612425dfc1b7032e079a14ac34d15760e7c1318b6116ca32b414a871f177e38fc4188b5f0e422d8c2fa85fb065a39625dfc295177e2d641a6839f04c62d8455d8a7f198e097c5b28e5516d2096c51e889517e22d8c0108721018e395a14acbbf16b20d346638b65157629fc1cf825f1caa2da41318b61047e03e46cc8e3f052a389c5b14e3f8e8e20aa14ac34d198e03e41cf823f04c62d845b28abb14fe097c72a8b69177e2d646cc8b5f1c8227344ff89fd10562d7c55d8a7f198e0d341cf825f16ca39545b4829508be0f941fd8b67106a1dcc4224cad977e2d641a68cc716ca2aec53f839f04be39545b4826316c2096c51e81b9023e0084656871f10562fc666380f9069a29fc51e8895112e38fc5b18b5d141e1c8432089f516be)))) (q (q (ReplayFast.packedGroup 6 0x3abe35f86bd1d413ab604480850cfd3aae20e885a9d53152c3ec8ea7812219fa752c031005e0df2751c6c30cf70d2441246778cf6024c33b4ea1811e022c33f47f78fee1fec3b34e9f907220d45ab4e9d8b0a1b044124e9b838e04a26b1c813102a16f46b183949d3312842754e97892e13aa74ac1c7025d3a4e35e87129d231c9c5cc4e8f86f60e041a482369767160c35a849f0a1616b43b382d90c2a1e3c5d94e8d96222d4c5948a9f173139067208e8b8ee62e2430e8b7c9a431b043618020943334847208a189d1300cc24f8a9a9d0f0d2c2c388249ccb048c1d04e41908a0fac590861d163d348641b883916910b7e19782df19fb0b4c3b44ccb935618744f64c6f88f2126c5414a7780360d2c53b4aa38e2a135c38e4a9f87d620e43b98a7f11ea211254dc3570082010c1d24a978c2a2a0c549c07103012a3e018802f07012a2e02280430e392a1e2db839495071d9c16c87a4943b07ec50e4a7f843230ea53dc5830b5129de0738a7386fa0dec170823694df17bc535c739105d299e285848694cb17bc68242d98ece0b643b74a1d85aa08d250ccb4b0c3a2d2210bc2171869282e3918c6e93ff224469049f98e4233f2010ca55004127d652089f493e728f44f949f1946a27c24f7ca5d13dd27b652489ec93d729644f549e994c227a24f3ca3113cd279651489e493b329444ec49bd949a26f24ddca2d137526e651c89b8935729144d549f78856332a04bca25012d269651289a49347288c4d1403f805a00fa01aca1b0069258e01189628e0b00c4382404f805a013a024c09b0091012e04d804a809300dc024404b806e012a04bca1d012d006600c8096802f005c04b4015802a025a010ca97004127d6541802093e729fc01049f194ee00824f7ca9f004127b6545802093d72a6c01049e9954600824f3ca7300412796535802093b32a4c01049bd951e00824ddca6f004126e653d802093572a1c01049a594ce00824d1ca650041023604680208117022c0104045808a0082021c043004100fe01f8020806b00d4010496394320082047c08f00410106020802080c3258c030400d92c60032041c9ab0105231e4ec88c69157276445548a593e622924a6c9f3129924264f9890891d727cc47548e393e6238a45fc9f3117d1ac64fc86b092f327e44bc492193f22482470c9f911c1236e4fb88da8aff27dc2bf491f93ee247a486c9f71219239e4fb88e6924f27d449349a193fe27a205cc9ff017126764ff89a292ab27fc4aa49079416241a4b2ca0b13410b464b282d083ef25940fb48d392ca234a4adc96512b5232e4dc88ca930f26e44d249859372267246ac9e511a920764f8881c925327bc40e492793d62072483c9e7103923764f6881c8d6326f435848db93761ac22bfc9850afd23664c3857e85a324a416848d5924e0b420fbc90703ed02e646c80b891a7237405c48cb91b602e2041c8d50105231e469808280c3232c03048c5918a0182455c8c700c10036455800c914b22940064c2d8d8630b23d5c7a90f55337e3538cde97f300e45fc4bcd80762f3268ec0451a3922ce35a88b29bbf17bc6ef4d2d869e34b248ac83d122938ce3978e329c730d3c71c4d878e46361a68fc8911a3d043601c810c8637027c18d4c2b8d7630aa18ec09f0639074e04e81d283ab02740ea40db804e036a5e9c83d17a50c6604f8318843b00a410e421f8052087a088c0390221042e01c810a84ab00ec12a42538076094a12bc03b04ad12c601e84b0896700f425944938056124a248c02b0921155605085548093009402445578142155a025c025009534be3a28c768e0b0b543824c3f911630fa622c88b188934a60208d28899301142644569815215a2078c02f01e103d601780f481e700bc07940f7805e03da197c0a7065d013e01f804e83cf02940f34c27808a309a093c041024d04a60208128825b01040964273808609ca136c04304d904be020812e847b00c411e4271808609c213ac04304e909be021826e895300cc254423b806208ea11bc031046d08e60188238846b00c411a4bbf814a2efa497c02f125d30a60198d2e982718ec2ba8d530bf62ba25fac34d1c7927f6026815893c7142430749cf8a121db24e1c55909d526661fd884a928714243b3471b8a9614f4406412b96ca19240958b648a23142435d87cd0ecd04ae44b8b5d025610c45b4888b16ce10ac598851114fe2aec216842f012e20d439d841718ee2d643208cf3141e27d44a189990c3a2d6c41784bd082e29fc55d85fb15d2040c6a9856b10360e5c11f871b1852304a288c51116c923ee284854c8e5316242e5451196c204ac2158b3108622da420b8277157228ec44a888b16c62d9c3d4883510b2283c5068a1113ea27fc4f289c31286273c4fe89e30a222d7c3a38e55105e2c6c1998c770bf62d6457486ff87563062288c8350f521c8472086a70ee630d467e82510daa21141668510852b23ec345412b8dfe39945b288811116225c5b38b690e522d7414a8b3102561c7c37f8c7716b2351450789f51332190441785fb15d2354c2b58bff10420d1c5fa8b1a9cc301340ad4bf58666178c2fd8b5915d219046a281030756283c4fa894313320e542e0823f09561c6237fc12b157628f45b086ff1cc20fe41fb807516ca1c7c5fa8b63065a158c3c4880e97eb1c845fa4e618dfe) (q (ReplayFast.packedGroup 6 0x15c3d18a8d15922e5c7cdc7e50fc60c5476e4f998d860acc3b44f978ada16f27cac56d124d3e4e19a83e901b20daa4d4c9a9107a3bfc5d849a993523cca7c8c019002a010a7c7c6f10dda07e47a84f8d8272248415683c71f1702bc0b54f878d661e147c34f898d6a1e443794f878e561bba7c2cdb317453e0e3ba85530fc53e063c68aca9d5b086436e49a98fc23ab44d44f219e862e6a4d4cdab16cd18de03089a90c6d3ab61db8ead15be38dc5b44ead9d5a3c827bfc2f5071938d642588471c6a1842756c335076e38dc65d884b07ca2afc75682ab1b2205746798f7b9ef60f1271bc84b108e0b942c18e151c6e3dfc0d08075183e185405e8eb09eff160c7bec5ef0b511f863f08c129ef7256c50a4f7981ae20b42f38aee9eef1cb439f8b8b0f522e327a5cf4b170d3d9e3c686f29dfb086477e4f4b8c322da23f0cf4b1ece1f827bac62b0c4e2fa27a6c3351e993dce1b6859b902e166c36c4f718c322e127b7c7a917a53db610782151a753dae3a288289ed3173c2e684c5098219f4048826e9ecf336c7864f658ae215cc44e4ca78e3e329a7b1c11d02a915f62be88a49ec32b345488bea9ebf08646c4c9c1119e1b646c4836c9ebb16042ed8f5b823a17327acc57b13413d2e7a58f329eaf1ad43c28dc69eab36cc6308cc30a96071c33e4f538de21bb47a8c2e304693d3e08e83a09e9b0f9c10a83689e9732ec3f04f498b3e0db4244820d0f3d3d1e3c688469e8b313c42b47e18fc23ccc7a1c74510553d06755841d0752092c6b88eea9e7f10741c94f3d93423cee50688569e731e343764f378d661cb43894f358b0a127c2434ac38d661bb23f0c7e1173629345658f1e8fc319dc1db87e115863cce7978bac9e63108420f8bea9e5f296456b8f1e95873bb45618a4116ee2afc78f4ef796e63cb45b84ac39dee29145618f1f17093cb6399882a9def304c77b8f2596562abc5188f1e9e47059c5f04ef79dee2c4c785ca2d15563c7a77bcf251e460cd42ba8ef7120e26844df8a0d10b63c2a77bc61b0c3e08642ba86a90d563cb454e8ad914b62ec46798a0f1e5224dc6728af90b7a0ebc07e8ef71c1d3cb677f86ab0d52086419a857519e6283c506893719ca25542dd85bd007a000442583e506de383c1e280ad07520ebc0b288a111d2042a794c5f310593c8e10c83350aea16547928f23120e24a44d08d61137e26bc4998985141a16f40008f291e172ec410c8f0a9e57238c4624f0b90561c7c78586d69e5306c4705803d083e215c29a88c71c32239419a861f0c3623041f3836f1c1e02b41d780da9e471a9c7918f2794de2e8a791cf23119e08646c8882d0be63c7c4258a2907ca0ebc7074f238d521a9c2ba8f25132e26c450685bb0b7a06c470583c11dff298456f8f1e878300f420f88570a6a0f042594e0b814202743454c13972229245638f1e8fc31f8420b8eff1e4e304c41f8b851706382c18787d108763c6e5618019002a005c4d54c139dea304c78d8b5e9df3124c722c00d12dd304e77c8b5d16b62d6458d8b670aea0cd47058e451252261421b8b31182620b2722c6a71c893be677c8f0516d53be62b68ef9160e2c7c5c28219066a382c79186a70f962dfa77cc6190ada2e445848b211c16086419a8ef91e47237440e8c1b191a211c425877107ca1b6c2ce836e9df31a9c77c4eff9e4e3bfc77a4f0d970618645b24f03866a268277fcf231e4a3bb477f8b6f16f22dac58e885b0ade3c0c5064eff9e4a15b47868b8716f62df45218a8515822c1c58f885b0432283477f8efc9e1b3c3430c8b889e1b3c3430c8b209e1b3c3442d861917253c362b68a0d0c323c323f0cef510da1f84793cb4b168a3bc630c8b4882d33bc40b447e19e4a1f8458d8b210c322c7a792c83d107e2e1a3f0c7e11e472d9c790ca3d15763c7e4238f1d9096103c5ed47e18fc23c6e5c4861916f93c6620f8e109e2323ac46847e19e221f8278bc34f04dd3c567558f1393422832788c56f1dda3c1430c8b93172229245638f0d132e28342dd85bd1d5612ac07c8b3707422084411834f06a22a6c7878c8910953c3e60f84870a4e211a786c33513421a9c7808b8a9e171dc44234f0983a622ac4824f07896600344bb4f058c322db2781c33513421a9c5b88f018e7220aa3f0ceed170e2dec5838b8516d61f8477fc3af143e2bb23f0c56d04322b0c5228ac1150a290c77e8917132e26c450685bb0b7a3aac42d885701f22cd4210841f0a6a22b441583a513061c7c11f82850626119422f81cd19121a2c28787e10aad3bf619a88cf13420db470786a90d56036406983e7113a189c4604efb963e18ec58e4ef98f962e2a77bc3e717c13bd65b28b8f1de718645c14ef182722f1a777c83d10762d22776ceed1dde2dec3258b6c9ddf18f43208b6a9ddb2e4c5bc863b170d3bae19d83909dd30ac43b54ee7971e3b9630e8b829dc714f42a384f09dc33ae424185ce9dbf0af47234edd8aa615445f54edb81de3b66204837a9daf040c2e04ed597263b4e30e8b869da306f40f34ecf894e1bca766c309061a082a765c2670e393b2659f8b531d562eba763c2bd1cfa1da2762ce7d0ecd3b0e24b85ac9d8302542a18ebf8ede0b6415f4ebd8e6a1c4a75dc5470a86121a75cc0450082173a75bc75318c21af435f80409d6b071c0964eb38a8e1322758c1c30301) (ReplayFast.packedGroup 6 0x1692698c5ff1a623f0212bc1f304ad1b1e5f488c91156243c4968bc713ae23fc68087af02d60c6c3c0800704321b1c7e9c25705093f3e19a8f4d06d622ac05788ff02d53f0620e8b3f0842107c31789010b12283c4ab83eb108a1dc431684170bfe0cd41db811d1f82215c7bc87a717d23d34162877f12660f1c483816b0d4a02ac5b28a591732176c3b48bb31d7208041d24d318c5a0fac422862f083a2cfc4ab841f08420cd44808fc11ef22fa41628d31078d3de650789b312063de45e34fc18c723d745b24901941e26cc47f88f9118e24043228f798a5e074c34542a78f2e0a9c796c62917251b360e9863e86cf1a943a286f0854f0cd43cb83eb076e3a7c3668629148e2b145848b8f054e01f479683af15de36045b6856d0ca60d9c42d4f2d866a0fac796885b141e283449b8ce512aa0dac1e280d70b3206ac57785bd1b022db2796c33507d606bc32983c516da255c49b8f7906d50a9e5c78b09158e2b1452385ff066a0fac7e782e91f820ea41d78b3715de36045b6856d1e5a21645078a0d124e303c4aa86a5108a0f141e186310c661dc415282a711562f9447f876902d61db4055854513da0d3c71480169e5b1ec43da8b8d1e5a2e2a7e0cac5148e0cd41f58da91f8221626d4c33507d61ec43da82f5171a2e2c1e186bb0e66255c4ad8937140e383c53f8845041a36a45c44fcf971e2c245628a47151217fc19a83eb1f920ebc5778d8116da15b47e78367941e28344938c0f12aa21141e186310c6607d416283669fa324941564fcf9512291c56283eb10b214dc46380831c3223fc4928fcd108a18c431988c10efe2e247bb882a9f9b0cd450089fb126e249c63883c5078607d4156805b042a05ac7e5c0d306dd3f2619a83eb1f8e14dc7e0ca0f141a24dc4aa8f931e9a0f143188fc111f223027e3c33507d6231c70c88ff1f8e21143188633118231ce7a682c518e624ca7e3c335140227ec49b8c711f820f127e2c0d906dd3f0e2c485e71eb53f0619a8f9306d6333e069816a8d9b0edc3cb8e9f0842107c792862916121b341d78cce9f6b274446e4ccf943e2bba366cb09066a0fac6678aef01ae0dac499893b191a320c50388450ee23ed42b689070b3e1a9424486cd17121d143764fb596da34bc5c48a9f171a34646744ccf96122b145238a8907d63ed45c48a7f126632344ca8c63140e211431886330efe230470c8d8116da15b43288cce99eb194467a8d009e4b18a45c74f118c7219047888b748f2f1e5c7924fbf8e6a330a7dcc4bf0ba53ede16283c69dff1aac35488a0982719047cb47978f2e304a4d4c6b51f6d1e5e4d4879716262ec47dc8eff15f13ef62b8857311413bfe06b8335075e2eb477f836b1266318c7de4111816604427dec83d105620b42f187390e962ddc5d18ba91b3f19046cf4eff9dfe0ebc06b833506da24ec676893318c624e41df83e5107a3ef46798cdb16ed3ef620b841d168220ac22f84610e3e0c4c0e682851c9204f27ddc201057d3c662108f189f73287c5d64f219266233c6318cf310b62ddc31c85890bce173464b811d16813bfe10c8f20992f2504506839310b61f8607c8c968f2f26a43f08797107a3bfa3cbc7971dfd3ede3c686ee9f6b17ec7b54fb38ada2de27d8c907137e1b5a7d7cc1b0dad3eb608e8fa68f2f1e5c7974fab8b123e8413485d30cd23e427d3c5e5097e173a7d0c269098e3e427cec09b013e0a323dbc59f120e1aac35386c904ae1edc18b82849e2316246c84f0b87262cfa780c15d0c2137c6152876885df0bbc17c82849b2304746bdc5e50b99252619a8a9915aa25244998bdd18e20e4c6bd80b30789252619a8f9306d6034c54c8ad51af625244a04d7b872639ec788810c929325541e28f7f07851e5e3cb8f0b075e252450f8aa692933c2c1d78949108d354623a83c09293345c5ed87a3943e28a23cbcf0b076e1e5c4a487a30c72190442a8d911aa22afc56985891af618446f888249b230cd442583e51c1e24cc63883c502ba18443098589183e290464447a3908e1e8c7808d911096216c1f28a0f126e383a780cf0b108e1dc419a884b07ca282c7804f818d761da278ec5e31ad1252610c88470f473e847c08f1c8f2f3c2c4a486390c821e5c7ce88591b221e8c42387711f4e24e460d8d871e033c7c7808a509f3b283c49b8fa68f2f252432086391e1608643cb88591b221e8e41587a30e8a29323d1c7a31c6a16245b74ca78d6a1bca3cbcf0b042a086401489490c82191c31c8335141e2834508893712aa37347c988470f2e345c7ce8abf109616241f2861102ba36441e247978ee2286c5118a4d14821e5c52a8ca71f353e763d18f9d194e2dba7d1c0d71f5125267858857141e24dc7a689491f463e9a7d4ca411b0228a27d1c42110ae01f403b8a0f126e3d347c9833518ce28344aa820f10960f941e1862706cf0d9c46049499e16215c50789371f260cd44a48d911f463e9e7078fa587ca212a7d1c857141e24dc6338a111b9a0864423882b0e3e212c2078f9d1f431e3452649498bfe3c2c42b8a0f141a255449b8f93066a212c1f28e0f06d60f1410c80d301ae05ac47f840f12923d1c56549498432283c49b8f93066a319c5088dcd1f4625247d04fa3941e24dc7c9833518ce288c31388aa9f433e7442349498e3e1e8c4a48af09f3f1c7c4154f9d8ee2))) (q (ReplayFast.packedGroup 6 0x3dfc5ac8c0f15d216242f38c969e5729f455c8a3b0bfe3cac3178f7f10b6283c49b8a7f1e862d7a7bfc6450c8e0cd41f58fdd140227ec49b8c7118c60dac1e283c310b2033c7bf4fdd8c8a191c19a83eb108a18b46398be911922f1c4eb8fdd10b2283c506893712aa3f3c1e24fdd866a0fac17a87b107861e044ab893714fd31ce19a8c729e572ae451d833507d63f743208cf3141e24dc6728f4d06d618bc056862d1e56036a7eecfeb15d104de15381371faf2c0c6d58b109f3f07b416182ac8c7f23a44818bc703a618fa645c5db19153de64748f79178e339429a80b58b8216ec05a810a99af18e43208f5d160904de15383b70f2e3a7c66b8dab026d20c6066836e826f04dc1d78ae91b0220c45ac48e7978a2112418c641157228ec20e8701083e108419a83eb106228044fd8a05126e339463189b710ae18b4317831b042a0dbc05680db11be239c70c810b0a6a1702056c0ad0af216f218dcbe906362f1a418c641083a2ae451d8701083e10841f5862f108a18b43b88f0917d223a44818f79178e074c6728831142626dc31fc68b0c7e14b42bc810b0b8120c641888569e131dfc3bd8b5f16c63bde39f882a9d07215c68087a717421cd435d88070e2a1da417f832b04d20afa66bc797076e3a7c153813716ca0ebc57b833507d60a2c49b85f119572d942c18cab04320dbc06685a892030edc74f83af16ca0a2c6728937083a2cfc57b8257083e108420b833507d618bc422862d19ae26bc631890110ad335e1d78af716ca17c466b4e49842a0dba66bcb650b060ebc57b8ad51532296452b8c8b16ea32ac10c877f06de2fa44558903178e23940e980db0af218fa655cb650b063f6c5cc4c8b823a0e8465583a5069e0d442d28477008524061db8e9f07d621143b8862d0c5e2d941458ce5126e107459f8af704ae2b5454c8ad714b2295c20f8421082e0cd43d3890116ea322c2f88aea991708643bf836f17d222ac5e388e50a6a036c05685c095d72d942c18ad714b22e647f286b5176603ac07085a50ed227ac25382b300e924067ae811d0cda19a41d083a510420d3c3b483051f210a2e20e8b3f15ee095c2c18ad515322b5c52b841f0842105c2ff833507d60edc4ab8a01141e18bc7bc884510ae240431687710f4e2fa4162877f078e2e640ae816b0d6a2ecc155861501561da42a189eb04020ae41d28119002d095e31c86411eba2dd209bc6c7083a105c09b809d0136027c55c8ab1105620b4794871f0bb22a9455e86411c1626cc4798919028239241454137882e17fc09b88f31232095c5758039006e00ec0a081cd08ca20ac189871f05152bae1f58335126e39cc707820f1e9a319c20f842115d627ec638862d1fa12bae1f58335126e39cc53f8f4d1c1e319c20f8421108a18b47e788c1119238644eb864515d60f1c4ad8a1510ae1ebc3c04aeb926e319c739862d1182247c4acc20f0559095e2ff82568df320b4358c5d90be62baa18dc6450a5e18b4784868a84af0fac49b8e0f041e0cd41b58f4d18ce107c210862f0c5a3f3c4608be91156247c48188e503a6036c0028e190c8a0ab41e3895912b626dc50a8cd6826f17fc4ab89b31402283c7ee8939126624ec60d83bf132a33b437c8137007a00e401b8a7d027e050406686871c3a1704540413784ae18b41f588450c5e17fc088813684af009c0128003027d04de42b899507d621143b8862d0c5e17fc358852f1a0214d43d7868b1062160c20f841d08420fac12b8215059632ec77b85c1026e3e7c1464257866a230446488c511f2243449889d706361e0410c82571dee17042dd80fd026e15dc0b58283114a07c41e342578bb2322c2d2871f09120a1412b86d88d63107c21088c7178e23fc35848318f4e34043d78b6116c61aec3998713100a13444184111883e107421083350c8a190434388c7178e228c47f88ed17d20b141e3816b02223a0a37cc6f90e0329f47948a688df317fc7ee8939077e24cc500862d07d621143178a0f12ae107c21089011fbe3de442b8fd70d623ca451346b18c5a0fac422862f08420cd45f48215058a1dfc16583c702d602dc0038009120e1ac437c870105093f5e2ff8a3b15d23f5c7f5cd8116b13f7e20f841d08420cd41f586390c8a19045e38fe31fbe289c6c08a3e9fc72cc45748fc316b13f7619a8c671fb91b1e3638fe314013fa625286f49fcf04740ab46c795aa1b1c7f1c9371fc53f9653d8b649fc70cd41f5836b019a29fc5b28b990b0634c27f0cb6501b62bdc05880ad0bb616f45ba4d31894a16b2363c3351a621b1c01380250006319c49d8ced027d1b1e54c86c69fa33f3c7e846c78bfe3f7449c83bf1266283c4ab83eb108a1dc4316862f083a0edc5b28a59167e160c7f088570f4e1b1c160877f17321ad45d988250ed20d3c1a8808d057d1b1e50788570f4e255c3b8841f083a10842ff833517d222ac5e388ff1a022e8435d8769054a0f1c0b586c7016e241a7f0c41f08420cd41f586390c8a2f1c7efcbe9058a0f1c0ae82aa9fbb255c316862f083e108419a83eb1c1e3d347e7820f1fa323247e883c69a633f746988af69fbb2a6452b862d07d6211431785ff1fad3f6e25285a49fb3083c5f04fd78c82255c20f8421066a24047bc8be91e9a0b1449983c7132a05ac7eac579016616f2698cb7514ae2a646984fc1893e) (q (ReplayFast.packedGroup 6 0x406c4a48f4ca03b0cd44a48d36a03720f442d8a9915aa215c5d387af0f2e295c80cc61b17d1405e35d8583104a183c1a8834f0a162a2a807c6bb202a19dc2c0882506a20d3c8078a8aa02b1aec2c1882506a20d3c545850b0ede0b6430a82bf1a3609ac5518a7a91ab1aec46a50139d82142c33f9011838618521cdc4c50ba60e6c38e500f9d82131433e81c718953b962ed8ee4a01b08643538d88a0170d3c7e9c6c310493ede135871c9aa309941cf4d1b833202f40784a37822220f409b86390c822c445d68b75027a21644478ba70f5236cc5d048b58c7a2e0c2c1864116ea18e412b8af70752176c6a881d1919e325a09ec6390c7a2e0c155815d0c822dd456a8a990c8a191c41e841d10aa1e5c12b83af111e2e9c68d813d066a0f9c18b8f4d127224cc6e68c711f6e1f9209ecd1b075e160c56a8a9915ae296452b8fd3127224ec6e68ced146e03540e8813d01f222d251bcbe91f36143c51b50079912213268dcd1b0bae37127e9c3af066a0edc786c5d71aa1399e3f187eb05960c626a8c5831c2a16a415580cd033202f40c0836b010a0f945ed884c99d70cd46a8495992b20f1a51bcc891a79276e59e8f5d16e504460888b8e91ab1cbc66147dd882e107459b83bf823a28dc7ad41119e1a04dc0888b1119d60efc5b247b78f1a21321dfc3af107a216c20f842110ae3aac2ff83350c56035c5d68a5715322b544478ba70f5e1ea45e388d101062e8409c8f7518ca276c35d83e7042a0c5c7a68939126624ec1df8c7119061edc1e388d502d61f740038fd28f6f2a6452b87a7054a0aa43b48fbd0f1a1edc5cc4ceb99d62d926a8c3e91ccd074e0e98edd0d1533ae41e88570f4e216c20f84211d5617fc19a862b175a295c54c8ad5167e2bdc4478ba70f5e1ea45e38ba10d7604e47ba900b07ce08545ba856d12920dbc069816b1e3216f44cb895513420f1c77f82a5200d252641e88570f52216c2108933132a241c6a885ba82232c444a48b6515aa0ebc32086450c8e18e42ff883d066a2eb452b8a9916ea1624308815d022221644478ba70f622f1c7ba83e719d63d32088ca9914ae189c31583af0d0a191441e88550f2e3dd444783e71e9a2e9c49c893312760c5c6e68c7119da04443f4494996ca17fc6c88ad50c821914323883d175a295c54c8b3f083a0ea45e9894907ce3dd44478bc70f622e9a805cad714b20edc20b8c90a013083c1b64d37866a0fa469b50078ed23eae3c68b989923162408e83a1074a38e41a8826b15363eac2628c909be337c41e3500195ee3ff62c48f5a9b2319045ba85890c72364457b4dab87da211416283c28f2f108420f8bc6826f04dc3cb90011ffa36ac58d50058efe085a801c33b1e7d400609b8b289fff17c47ed4ffd8c522c827fdcaaf002a006400b89e69feb1d2c4154f699a5e2c8a772c581023a0e941d0834f06a23da454d4137826e1e5c7728b7b171e18846d58b5c9dcb04dc3cb82a71dca187470b882c9bcf2bc459c8b6f1f5a2e52153c6291bcd06ae3148b64826f0a9c09b8b1516d23fd41d78baf1e522bea059c1ab016605aa7fac2a7026e3fd43cb4ff9894a16aa7facb69162a160c5d783eb1fea24e460d8b690bde16942448fdb1ad22e746c28ba49fef1a9c39186d89feb0cd41b580cd1ef93f5e0d68fce9b5302bc1e388a985e60ab209bc2a7026e22a21c6cac5148e2a2419a83eb171e31cc50089fb126e31c4631836b078a216442d8537031602bc6d481af071931ce19a83eb108a146c63986f9031e064c1e28f0986d624dc4ab48a996ba36ac5c746f98c6a22ac4d34137854e1e5c09b86f91fad1c0600b89ba8df30cd41f583b71d3e3c2445483a9075e1be442d8a0f141a284c49b8ce512aa26dc1e283c3181e17fc19a83eb076e3a7c31788450c5a0b147f98701105a3fae2f986b11c16289c7f54ff38bfe2cfc52b8a9915aa2bdc46288ab11c623fc7f78fe516e93fc61b780af01b53fbe56b8a590b063d746458fed8cda19a42198e1a9fbb005c4f546f98c821be412bcb3f04ae2bda454cf090b0617fc19a83eb0c5e3cac4548d4f8c5e0cd41f588450c5a31cc000885b141e2834509893712aa26dc6338e0f078a0f0c1078e0b071323247f74001866a0fac3208389000200145588abd0bb2387464b80cd180500060008c671a9e28ca002c64707d62114639862d0c5e0cd47ee88ab000a00e453a88ff072605ac4a0895507890e2634386410c720cd41f58fed1fe2026c55e8f5d1c3a30c455280cd01f20e240a04ff18d0e1904323863907d62114639862d0c5e0cd47ee88ab000a00e401b8a8111fe3d740b58a69078a050447989569e5717fc19a83eb115217fc19a83eb108a18b46398ad51e563fc27f7cfcf124a3fba795ca571e5522a650089fb126e31c46318e0f1e9a0dac1e283c310b2216c10780af05ea191c4544ff190b6283c506893712aa319c70783c5078623041078fcf123e3fbe03e82ac9fdb228c51f8f5d144d3cae54c8fdc9e1317fc19a83eb14762ae453e8b651e560ebc5748d8116b219046798a0f141a24dc6728c0f12aa18bc42283c50c5a3c247f5c8c11156231447c88e51fcb3f5406d816b06de06ac10785c10b7a11cc4524fdf957228ec2ff833507d63f7c42d8a0f141a24dc6b7895507260f140d5862d1f9d3f7e53e8ab9147617fc19a86411fba) (ReplayFast.packedGroup 6 0x4cc5068c0f171e1654480413380fe2c4408883a9167e0ebc57b8fef16ea2e3c317862d107a095c42d841f0842215c2ca8ad51532295c1f5833505163de449b8ce511c22fa410a836f1fc232aa088cb8f03562e3c5888ee70c5e165441e86c71e5501fe5c78111026e04cc5888bad09660ea41d78b3f15ee223c03f8f111a2901fe5b2807f15ee20f419a8ef3174e2e843d48ad714b2283c6b58a0d0c3e2dd42b689a10d4a1a9c5cc878d0f6e322425185030de628743b6407f96ca20f403f8ef285532874377407f8dee2bdc1db85ff05522d94315807e85532b5c52c86cd1fda324203fcb6515aa2a6452b8b11141a25545078ce5126e0cd45ba856d0b763e5c4d0847500fe04e40598f7507ce08541e3836f05522ff2259c13316ca3bcc09b811102660cd45888bad16ca283c49b8f4d1f26223c5d384b30c8e191430d8ad51532295c45a8d91167d1b3608e858915ae29643668c910ba638a41d184331f4122d63228647126e3d346b78335083a0e4412387839eea2f1a366c11d06a20d3c2e984c513d5186e56a8a9914ae28446e68a0f1ad624dc4c680d70c360db45d0820d0432090439287a917323dd42448f9b178e1dc412486f30d4a1c22259cb11107a2d942ff888f174e283c6b5833509662e847a087a9167e1b3457b861f0f062dd230fcba716222e843928589023a187c35286a717321e344128351069e27ac5f28a1d09321bca30fc58915ae1c1c38484ab047e174c1d183a50cda19a41a8834f0866187a3c1c335107a283c49b8f931e9a2b5454c8a57141a2554672856d0b763e5c77e84af1732189c7ba87b711821e5c1f288f901660f12366ca0f126e035c1b5836d07ca08647a844b396222d9450789371f260cd430d8b6509662c4230fc01913d512ce57b86f7107a283c49b8f931e9a2b5452b8d6f066a12cc30f8b7489671624259461f941e3394506856d0b7626847ba847500fd186e56a8a9914ae283c49b898d01ae0db4106821917321acc12084891ecd09062cf86271ed904f62c88351104904ce0888a0f126e20f419a8137076e04cc31c863d0c822c445d68b8316ea04f445a83af1e1904ce0888a111b9a283c49b883d066a04dc51b8b11175a2e0c0998af704822e847a08b3f111e2e9c30d87250f520f9c10a831706de1f940668777173217c44a5461b95ee2b5454c8a57175a28446e68a0d12aa283c6b5883d174e1c943d486cd1342187c35386af0d5a186c5cc88c111921edc44e89d70f060f940b38f9b08420f12366c8170aea1c1c5ba84ab1b1509060998af71622283c6b7833504822dd42c084b30b022c441d48fad167d12ce7d38fad1bc909065c1883d141a0cd42ba89a10d4a1bdc57b8ad514ae283c67285bd0b7603e423a824107522cfc25985f1202512ce41185870b0a40641d14241941e33942ba85bb126e3d34764861b17d201fe48189730966284c4db8a0f19ca01fc366413397062c4409b888f04822e8419a883d141e24dc1d78d371e9a2e9c3d481330b021c946ff85d71aad04ce5d3872515aa2a6452b8a111b9a283c6728a0d16ea15d42de89a101fa040435786ad0266227418a88c10aa61faa120cba71622283c1d78ad70262013c5c18d6f107a0cd437b8c090482318466c8de581f23cfc59f4cd994b2318425f8db30bae071c091867d0a7a152c7718e970e5e27ac75b8d4884832e9c5078937075e3d3469b8a9914ae339448c8a0d066a2dd42ba85bd134216ec07e810108ea04cc04083151e0e083c120828482672e9c1d78ad51532295c50989b7141e24dc76e861b0d16230409990091139302638f8e910d66129479c4a37975a160c0888a0f126e0cd45888cd915ee28dc59f83a9181128de09b81111622223c5d38cd915ee160c5078dff146e2e8439285f11aaf16947ed84891aae2e62604c5f10b523f6c0668de5173128de6048ad70b06385451b8e150be216a480980e11d5d18de28d86369d93283c49b8cea99b304dc0888b11141e35bc49b8dff107a0cd41d7888f19b23b2459f841d1e820e4c5d08fab81f23182764cba71622160c70a85ff1d922e843928faa9d932e9c58885831c2a17fc7648fab875e3d3469b8faa99b304dc08885ff16220ebc4478a0f126e34dc09885831c2a35bc6ff833516ea401c5d08cd9167e403e20e8c18a00f2e9c7a687251f55336656b85831c2a28dc1db85831c2a1aec80a88250f9a0d441a7867f13d6070c66c4fab95aa2b5c52b85950c6e143c28b851b19123ab47a8cfab10993b26588871f1d221acc25288250f3e1bb41a78f509813160c2ed85a901c2169470a811d0b9e11dc8058044822304445c74a378b06183c80b85030eae401a4a4c34f18110e6e23a84b2822304442ca883d026e0edc51b885b10ae105c3d38b11175a295c52c8ad715322b54764888f174e1ea45d0839b15ee403c5c18ee516ea187c4a4501984d227aa809c8250b4a0d441a7849713d525e619a88cf133a0dbc06d800902ce13dc3034949907a216c42b87af0aea1e5c4bc88e1066a404c4a4805f07ce08541b780db0012059c05684f7132e26743035013a0321e5a807c6bb0b06324480b882506a20d3c8098a8a87370edc41e8ec910ae04dc4478ba70f522e8435d8a5916221e9c098900f202e2e0c80d8581104a0d441a7839b1515406e1d78ba715aa0cd45ba8575203a))))) (q (q (q (ReplayFast.packedGroup 6 0x24e46e687e88f07187c55e43e98262190431c861f16e50176120807f107a0fa43c1805d141a303c5328e4080bb09041f4805d0c3a2a1251bcce50b8501763c1883d10ae1ea43d7885b00fe017412043c1907a216c2108eab07823c642e1405d8c3a017250cc3b70c5e2864316861d0ef6290c5608f308f0704dc03f824107d2225431fc61d17010fa603f8137112a09041f5883d0b060fa43c18a0f141a2844509893719ca35ac60789551b9a26dc31788450c5a311c3b9863f14d22a342f98fda8c7f20f41f588450ee61dec3b8862d0c5e160c2ff8595066a18fc6a783c507860ea47f585a9019a0dbc014828104f609fc1078a370f521c3438487eb0d5a02842a888c5077a22947ea84b0946f160c2d480cd06de083c01485ff0b2a20bc51b87eb0142231445588e311fe3f9452e4a37854a1e9c3d882ad124a23247c08acc8c7f20f41f588450ef6160c70a862d0c5e0cd420b8421083a107c31f86b1146616a451380cd06d60dbc140827f0fd61ebc3d48a3e8c7f107c20e84210b060fac19a863f0b5203341b5836f005209fc5138281146e1faa513c0a11db918fe2f98e0b0c7e289c5f44c47866a294c5688af50be616a406683e706de275e46482190f03275c3c04783912a20f442b878317fb29a454a87a9116a2a425ddce230c5a16a451980cd07ce2fa252ec7451bcd28fe358882f1c460fac31788450c5a1dec3b98a331ec21cb45788b3919162dba519ca33147e322c5134783907a22543c1885b10ae28de3d787a9146d02d625580b4946f17fc02e463794961cb4527405d883e10842ca83eb107a0cd42f78a6f149e2b343cb8e191a0a25a46718b9504321dcc31b8a0113f637fc49b8c711c861b5c1b7805f00ba1aac7c64783907a216c20b8eab0b06295459e8af50f06322c5b9478395ea20f42f9882f0e3e2b44529885b083e10842ca8335116a34145cf8b971a02086435387971c3225a431b8a011bfe249c6c386d90aee1df4248463787d618bc422862d0efe23021f4c5830bfe01fc12083eb107a0cd41d7862f07d2283c5068a13126e303c4aa89b71876319c7a68d4f041e18b4210841f1c163f421f4c07f048204dc44a883d10ae216c1d7862f0bde29bc6828637152a0fa231bca9f0f522e521f4c3eb107a0cd45298ad1173e2e5c6808a0b0f2e1df43bf8be8848301fc09b824111162c4a120c07f026e0fa44458b671ee222545d48637141e35ac12086390c822ddc2c488951752178c2e584ab097e2e8c4fc8d2f173509065068a0f04822be441e83350bf61e0c45a8ba31e822d046828b9b1bba1a9c25589a10ad615b45dd8b768f0717ec6b5883d082e10745a088b5174628dc3c18b76946f34bc08e8b9b074a08fc45747838ada249c3538d0517350d9e2b685ba8483283c49b898d14b62b6454e883d066a0ebc06b8d3706da083410c8241173612242cb8367124d18de44a8ba914b62b6454e883d066a28dc32386450c822ddc2c48a5d15f218dc5a0841d07522f4c79087b11e9a1e0a54bc7391985297606b83af0c822ddc31c889517520cd469785e31736172c10c84ab097e0db45d1893913a227e251bc895175220f442d8eab10ae105c5a087a70f522e8c35d8adb14ba1ce43898715097212f4134826b13de259e7c88351023e0e8245ac5fb14d51b362f18bd087d322d45088dcd141e35ac6ff8a0d00fe0fa43668137170a2a5c57c85f3112a2ea431e883d066a2ff45378ba30e4a29945cd82190d4e249c3d48967146d2ff65c28a5d107a0edc20b841d16823b945378a6516ee2e8c5fe8b9a916b01fc1f486cd026e22d45c24a97916a283c506883d066a17bc6718a6f14ca2a5c5d18b9b0ad62eca45ac895175218f441e88b510ad30261d78d371e9a2fa25fec57517671a9c4934a378ad63622481c4f30dda13bc29289018a7615a21f4c07f066a04dc1f486cd1202283c5068a111bfe35bc6b58dcd112a2ecc57c890316820ea41c8824b1e4d240e5d4883d066a338c31b8a3717fa240c4b3ca5b153a16545378a6517462e6c3538ddd1f0622bc4d086d908d609f412284910fd6259c2a88971113a15e42584bfd916a2ea251bc5f319c6160c19a8a369767160c19a8ce30bde2a5e1d78a3794de29945d1900d1735240641e8cf316ee216c31c8859120222545d449018f523e12366c07f111604da30dceb10c290fa603f81370842186c5078a111bfe24dc6e68901111622545d48ce3116a0fa231bc6390c821b321f4c903075e2be42f98583066a18dc1f4836f019a16ac2448a6f14ca2e8c6238b9a8c6f0ebc57c85f314b62b6454e85830bfe165431b85a9019a0f9e19a83e71c91240609b807f0c3628446e68a0f126e222c44a8ba919c62b6454e84210bfe165445a8900920708645328b9a92033d3419a8c6719d618de31b8f9a916b1ea479346c78bde3f6a30dc41d107a0edc363861b0c7219044458b4115f21b367e18b768d8f107441e83b70c3618e4320813111162ddc30fce1d1a360aaa30dc8570f4e160c44a888b17522d043d48ba30d7620941a8834f13de12ce5d9850b152e0a2e808860e8223222c5a0407f80fe04440d5cf2516c9044603f81111dcd04ce3c286ec82232c4403f811107522e3c1d782570b2a0fac41e83350266283c506893719ca303c4aa862f0c5a06ac6d58ff3078906ae03f8b110222) (q (ReplayFast.packedGroup 6 0x1ab45c5872d0dde083461d83af12f102b609b807f0002222c5c68b911612107459b80ad16ba228c31c88e115de256450089db0fba24dc4188b6c8fbb179c3ee48319512291c5628b5d0f2e0fac41e83350ada249c47a88309433108420f8e1912fe18c43198f310ef60c5c2aa87e893b718e4326865116f63f0c5b649598c72107459b83eb158a291c544883d108a188431886330ef62dec7988fc30ca22db2470c3eb158a291c544883d066a0ebc0868a9f191a2e2450388450c6218cc3bd8f310ca234bc5b648a380022d7403f841d083e108409b888b17220fac5848ac5148e2a2441e83350482228c50089fb18c6215c3d387af0f521e5c4688b8b11d61aec4708a9716d923866728b5d021a291c544856d124e23845c488f584323f2c77f48e1816a3cda461c33507d6043420e86310c663cc41f380d31e323e5a451c33507d62c245ae8a89148e2b14120810d15de20f4422877310632e243c1c5fb1a090176464892507d60cd402e424187d620f44998c8d18c6281c42b88450f5e18c4319877b1e6102b609b807f0002222c5c68b911612090405646b18ef21f8a30fc41f084220f418d4241800a215431c841d166e105c1f5883d066a0edc1208aef0be61f746ca85a91dda033425988451c9a280449b836b04fe0dba259c773018a2e22120c3af153e0902056c07f026e00044458b8d17220fac41e80ad141a303c4228773048329945c440c58d6a160c2d485a5104a03841a78e88815b20f442b87a914de2e2a000c241000202b43148b02815b0004120807f026e02b40628895161d074e28f8614818b20f430e8b070b0629b45158aa9066a074c42d8cf30a6e216431c8647160a1ec43d485d91b8a30c44688b0d098a03e463286bb104a03144dd81e9069e095457f83971186303c4a041d3960e160c5158aa907d60cd45078a0d126e303c4aa862f108a0f141e18dab0c5a1dc43b9815d054a231445588c91616242447f89250d6a1da415586150a8a074c0b58007015e087c1b741d3834a01f433f82ad1c3a07b441840ad80fe000412083eb026e107457f889503a62b8466b80ac83a7000403f8137112a090409881d30c7218f43208b070c3e2c120e9c3eb015b2c3c20e8aff083e108420b8a6d14562aa4420883d076e18b4317861d160e160c0568a0d1422303c6e688450ef61dcc7988a2711922c2c3d789310d6a0c6441287eb06a20d3c744871f1ea502b62c18b0f145a215c3d387a9161a1aec4128351069e12cc54d4001848201fc09b8001015a225431481d28d0f0cd44fd8c7107860bd41e28a01126e28cc04188c7178e249447f8fcd0ae63ef40b5820f1f89074e0e986b10c8218e441e861d16b61a1c1d4862f1fbd1ac61f5883d066a216c5078a0d126e303c4aa8a330c5e21141e28dab07d218b43148771118a2d8c471877316be1ad41c4820d1fe10e263a286ee83a720f430e81d310b618a41d783e9107a18bc30e8a3b14fa3dfa0e9c3af07d20cd431783eb141e283449b8955146630ec7a683c50786083c3168388821b0ebc69940ad883a225405686390c8204340e946879fc62d6a0e9c6291fc60a9a086c3e9021a18a453e41d191ea0daa086c62f10aa191431686290d0a28ec52e8b62815b043441e81d113f6318c42b8bfd03a20fa441e89fb18c6215c5008ce5126e074c02d83e7083a105c1db8629054e2aec51e8b3116c62ba43d787a90f2e2d844708c9101b602b45ac41d383a20fa441e89fb18c6215c19a83eb140224dc519862f03a50fa63148ab886373e343cb41d38c5a18a479887af16c5074620f842107d620f431788450c5a18a451d8ab914fa2d8c3bd8f3111561ebc4828857142626dc0e9410d883e10841f5883d066a0ebc317810d140227ec49b8c7118c628cc61d836b1e9a215c10780d7157229f45b187af0f2e3cc43118f8c821b20f419a83af0c5e107c1f588450c5a18a430e8a3b157229f45b1877b1e6223243d7892510ae283c506893712aa017661d8fd712b100162c085831dd9000603f824107d620f419a8137112a017431c863d00023bb45c085810bb200145768f5d0b522cd4066841d075207441b540058c7a2b045428a430c8a191c41e83af0c5e3dfc42a8a190f2e280450189371b9a36546048f4d0ef23e6a000c6410c8e18f444a83eb107a0cd42c183e91146001418d83a9000218bc50089fb126e35bc638836b07260f14057810d196a02ca31bc007015e0f9c156431b8c821ac46ca863913b61e0c322864707d620f419a862d0c5e1a142d480cd063621645078a11126e37341b5836f04fe1faa18dc3eb107a0cd43d887a9178e20bc31b8845140227ec502893718c626dc51983e7063518de3bd87730c6e2fa2002c6410d6218f431c883d066a294c5688af516e61a1c7ae83a9000a303c64b48a38c821ac42c18639083a1a1c4ed88a2947f0c5c3bd87e49467009c014836e93b729a453a8f5d1501228e20e84170c82388c51986850c5e18b431c878310aa19143cb8f31147e2eea3c1caa515623d7455e468793b62bd21f4c5830c8e18f444a83eb107a0cd41d7862f07d21a1c0008a0113f624dc638836b18763d341e283c3019e083c0b588ff187a318c42c87b105591a1e42a83af0c5e04c432086450c720fac31686870d0a228c3c18a5d0c3e2a0252ec7971e62302451fc3170ef6) (ReplayFast.packedGroup 6 0xe94411834f06a2173c25b804280bb107c1f5883d066a3364633836b1e9a03340b28a0d181e25544228ad516ea33ac3bc805d0c422b345b24165907a215c3d487a7076e3a345ba88d51741031609b88a3174e0fac41e83350d06335c1d783a914ae2a6456a8af703ca031442d8a0f141a33946078955108a25e41e183c50ee21de43b982a5031e2fa44608b9911d223e448f86b502161be405987690ada170c3b68545124e11d40fa88db055a1bdc17487d8821733942ba816502ce249c08581f50b8611d444e40c599ae0ebc57b8ad51532295c1f5883d076e03144998c8d0482318c5038857108a25e43d387af0ee21dcc68f8aeb1705031620f842119ae0ebc56a8a9914ae0ea41f5883d066a03145b2856d0782283c5068a1119ca303c4aa8dcd12f2353c31986310f5e22ac46488ff11da24941f3862104fe0dba1f3c56d01a622e213fc3350502083c13f82ad0fd60f1c29680b30b850f062b6883d066a215c3d487af07ce034c78c8d4f1402339449385c308ea0f026a7c83d12f234ca1f3c3e71a6718cc3188f30818b105c66b83af15ee2b5454c8a5707d620f419a83b70b2a03145c185751a66283c5068927181e2554352884512f2188c31287710ee623044558b99123e23946a7836f01b6001c6d44d4f841a315a699c575107a215c3d78d33019a055407c85bd132e303c4bc8d1e9a670f9c68fc6230c4a3cc2062c3a9167e0ebc57b8a7b019a0dbc10c80c51731335e1f5883d066a3364633836b1e9a335c461885b141e28346728955078a2b545b286330c62166431088c10b7a23e405948c39186338e3108b649187107c7a6833518ce20f44618a0d12aa2b545b286330c620172461ca9915aa20f442b87af083e108461d820f1e9a0cd4633879719c6265c4618b649a2b256c5034ce3866a0fac1b5895519d63e3266cc3eb107a0cd41db8933191a31c46318a0710b6215c42289790f4e1ebc3b8877914ae2a6456a8e8d0d6a3cc40c78df099af0cd41f5836b019a0edc4a58e8c996b167c6418928917f079434e48b1907a2f1c3cb88be8cab22c432a48a3914632ae66881369923225c4164c8b8e5a20aa62cc8971e8d311e44b85f51ed530f660d88dc806f00dc01d8a8d051308641444c098142027c3f54bfd907a107c42fc7b110b11e863d0885e952f3e7410c8ac893ff27fc475c6b5152d02d647580b497a300bc01985af14792eee05280a90d452b362c085a8952f00c40198f66948b347c0078a450b12297430881df030129d670c88bb0091228e4518f3294bb195c34e4a538aaa01844c140818102155445f4a43891e1dd475649ff98b2103c4ff48a3914604da517c5e912fb160c7ed48e18bba2f42451c891175904de09b88a3112a228c1c68b2d16422c9c47086390c7a190458f8b1d0b1225f245fc7b1062a22fa4edc9790c5e18b4460497d907a178c2e585cd095612fc25d84b7164a1ea44be8859141e35ac4fc8f6892fb105c20e8b17024a048c7fd89e712b30d3c6a848e191c20e3459388a3165a2c844ac8afc92f30fb44b3c77b108925664be8967107a216c5078ce513b628446e68d6b1bfe25e45928a2b164629944ac4a2b915e1dcc6be8c3493b71e9c3d48b250d761ce454b8713163a12ac53783671635259e41e8aad14e228bc20b8421083a2c5c4be896710ae28446e68a3f0c5e18a47cd8b1b0ee629945914967955e28c43d387a9164a1aec39c87150e2609a413584b9097a259c021497d8e4a2c944bcca6f12b318a458d48f58e821ad44c548e1871a04dc595888b114522fe6e788589173042c2de48a3871a2ca2418c6af048a1c222f3c6111a3616b21c6c137076e0cd40008a5f15422b7458a838d1d3e0fac5d785e7075e22545d58831173a08643938773108a28045018dff123224dc6e68d871d5a1b5c1b78ba50d4a1aa43558a6f16d2123c47a80d901a622f445287390092231451f83170f4e22e41434831962a2ebc2f383af0f062bea2f3cb15175e20c45ce8a9f0bcd20c65d78b930c522da476a87dd8b061b1a31bc62916d1179e44a8baa871b000409b8bb111160e3228cc8bf11890e360008bae8553154c28c87e2815b16042eb85a480ff175c2d44001826e01fc44a8001026e01fc4458b9107d62c245628a47151220f419a8b8d015a0e345ae863710b614dc42c87b10fba2bbc1548a0113f624dc63883c5035e2f1c34385ff0ade3bb449385e711ea228c5c442a98f522e2c35d87a707d620f442287710ee62e243b48f7705511f761f58335075e04344998c71078a06bc3108fc68c6f2d741f58ac5148e0cd45078a0d126e303c4aa8845078a0f0c6d586210c6218cc3b88773115623245c488ff124a1ad41c4820d06de034c2cc816b124e01f4259c1f505590e361f58ac5148e2a2441e83350fba18e4002838d075e0ea45778b370be6276c7ae882f1b2a3bb45b68653096628044fd8dff126e31c463183c5078621643d88f77178e2e2449082190ee618dc77f86d689670fac1db8845096616a421a80e101d60604155438d8fba16541f5883d071a17fc4188eec91473ddc4174831866a180470e83c5019a3c223eec59507d62b145238a89107a0cd442d8a0f141a24dc6078955108a36ac1e283c30ee21de43b9818f0df223144648061171223040b3860311c624944be86b5124e07d4156889d0102))) (q (ReplayFast.packedGroup 6 0x12c42d9838a9187145c11f81eb082e25a445084910ae60e2e493833107160e7c5584781807a1e02289c8350f5222e442b8533007a216445881b50e421dcc60487e31c3225fc28986850aa922e63d487210d4e20d43b98a0f141a28446ff8d6b181e373461a86d518d222bc515884518121f94166851705d606545f3478197d21e02458c7a90e421dcc17b82ed115e272c3f248a391023602446c1bf024d1e0629981b5178d1de61c982f707291a1e131829e8c9f033c19c836a8c6b225477b46018e9211be02684ee86371b9c37485288503208475f4241894202b2062c60104fe04dc44c831b08de09045cc83eb107a0cd41d780c514fe3234140446f88de090223ac01700320102237c3eb107a0cd423780c4863709fc09b889908ea0c6c300827f026e1a1c327431b84fe04dc44c831b08eb11d457b431b84fe04dc300889917760fac19a8131009e0c6c0868c8d140e18d218dc27f026e22645dd8131009e0c6c5b2463587d609fc41e8635026d0a065038567108a1dc4140446f81ae0434499893b191a320c50388450c621dc4631889915aa2a64362883d0ace17743a08b75100a15b43d3859f120e215c23784930ca225a43cb468787d6107441e8335076e043452b8a9915aa2cfc5cc8933191a22646318a070ace211431886330ee21dfc34c8f310c723a0a327c13704fe22645dd86010262013c5b2856711322eec1f5883d0c9a1a64351863903c6077c32789391266323460d8c63140e215c42287a70ee22014405871f0e6a0cac5d080751aae3a642c085851d65193e32683af07d60cd41b580cd14f616a440f85810d02152c2a18ec48c9b00bc01985ae8c6b21143b888991776159c3a084f10d46203c402893f0a92077c192832b002e08d2300c27f026e180430fc5f5112633a2140c10d1266187c2b682808c3f241c3538d2b17421cd4402460184fe04dc5d6888d1e5d11d60f285670d450f9e2b286a2878307940ad43bf8656202a18dc56718bd09fe09b805d19a22c42107c36f199e0f1a0f7c1ef043d017609b8cd100b904fe06b813e8217225c794408185ba0cba02ec8a3026e01745d38081041e09fc085420f841e2b5454c8a5707d60cd432583e716ea28042f085d5126e2bdc0868b648217083c56a8a9914ae0c6c4fd810b01890c6e1078ad51532295c1f5883d066a1a0c63986330c62042c499810d06362bdc32985e116e9083e1df827f041d0efe3258280841f2b5454c83eb066a0efc50089fb126e31c461d836b1e9a083c2f48b65021a3e4c57b85e116ea194430f43bf95aa2a6452b80c51a9e1944140c5dd16e903162f48b6481032b5c31c808107820ebc1d48af7167e03143258b75077e3d6c08e8435086616342c585d113d612ec00b40c5974e0ea459f83af15ee2b5454c863907d620f419a8b831ffa2dd43298651018a27ec6388c63078a21640ae868705562d92062cb83075e2bdc0f28ad51532295c1f5883d066a21144bc87790ee61a6c5cc854f018a18cc4558be911fe2f1c4588bfd0502283c506893712aa0dbc66783c4878302045d38ad51532295c1f5883d066a0f04326864f07ce28044fd893718e2318c61d8f4d07862ff41078c5087cf193c32683eb107a0cd44bc86010c4618941e28be912b62f1c50a8bfc87832e9c56a8a9914ae0fac19a8b83078228044fd893702160dac5b280cd14f50f065d38ad51532295c1f5883d066a1a0c4228c730ef218cc085893306d604340668af703ca0c6c0d7865303660f145ba89571ec635bc785431b87d620f419a8fc91f9e3dec5fe410b87d620f419a8c7118c60f145fe8537035e3f1a040c639082e107459f8081075e2bdc1df8b750c962e9c1d78af70216280c6e681e5083a2cfc42a863917063ff45ba865115aa2a6452b868314321a6c2a780c517323a440fac7730fc5042e56a8a9914ae0fac41e884512f21dcc0fa8b99083a2cfc56a8a9914ae18e40628d330ca23ff45ba4081974e2b5454c8a5707d620f419a83b71d1a02044998c8d18e2281c42289790ef2042c0facb830c9a347a085c41d167e107c56a8a9914b2295c31c883d018a18cc69988c10ca2247c5ba858919de172c3078611024611fc0ae8041078e07a415640c592fa2d92040c41d167e0fac19a868318760dac10780cd010227ec085864b16ea07d45b2810d018907d62c08ff8821731c419a836b019a3d3420e8b3f083e108456a8a99107a2e0c53d8b65021a3e4c57b81e51ec62dd4328831a81033d3420e8b3f15aa2a6452b863907d620f419a884519d61de44558f31134e1934328863517062dd4086900080bb228c1f5883d066a04dc341805d174e295c54c8ad503ea216c5078a0d126e33946078955108a25e41e183c50ee21de40c78be9118223a447c8081075e0ea457b85e10bda2dd45b2810b01663e5a0fac1f504ff0ebc120c5f715ed07d666c85e907d60cd45b288c3021a2dd42f08af682cb23243c040c595ee07947b1405d91460fac41e8335026e1a0c5d380c500ba216c5078a0d126e303c4aa884512f20f0c1e287710ef21dcc04083af07522dd45cc8af7167e1ad40f2811d1ec633bc0668b8306de18841068c5716c902060c7833507d628cc41e83b7187608341078ad51d1a2fa446086b51302247c37782ad0e3e020202ec417083a01741d78a5916ea2cfc57b811d0742) (q (ReplayFast.packedGroup 6 0x289401783ab128e27d430c89f30bb21604711402f801e0044009899f13de222c51485fb005d289651a800f0022004c4cf89ef18d2279c4458a2507560ea451489c51459289600780110026267c4f7888b146a054c5308a15149228944d58e37147a31a44f38a39107a107419d8a451462035c7d4856d105604dc67987471952283c5268bb313b12916008800f0026267c64089ee928f28e420e833b0c82251a017c02f005a003c6c0815b1483055c0ed812e9463298451885fb145128c64458011001e004c63489e706762f44008800f0026107419d893317ba0e4c08185e313e92856008800f002631a44f3888b147220f420e833b1c2a28545188a450bbe17e452089e50206035c425839307ca272a522c011001e004c63489e7142a385444583c113ca035c522890712662f467d2836a948b222c62c8a4d0d4e35a45284a31942a222c0098011001e15b42b789f51356177c32b8a44942b004c008800f13e617ac5e8499f9472054c51a899f142a3a945184a158026004400789eb1c2a0fac530841d0676004c008800f1922177c2f585f9148228f44f2810301ae28521e0c02f005a0f0270ac02f005a0eac5148d9514b1267e0098011001e292430e89ab0026004400786291c2a160c4f94153802600440078ef702a627bc4cf84390876025c0078013002219bc3328cca933f003c0088013133e27ac6c8c88110d5054e4cf887b10d63bdc007899f1b223a5451a8f0914b200440098c6913ce0eac514815310f63bf45168ca9005a00c421c827508a20a6a784ca35133e3bdc6c8800f1d2a004c00889eb0022003c0098c6913ce0ccc6c88a4110f618e443584170862251c5148153089a212a6c8c87b1b213bde4cf8f0910d1353e08485bc933f28d46a78ef700260044007899f13d53c2e5ee839498cf10ec443866710d9276e41c89da933f10ec0098011001e220443686390cea071c0de8a4102a627946a9899f1bea040c01680130022003c0188ea513ce0ccc1d58395047e319c5168751053d319e1258c6682a700bc01681529d4b0d5c7524ef79a9e3bdc21d8f0910d93bde0098011001e19c433a8ef69e13004c008800f110227aa6a7c7d31a9d3c1e1fd83da9dfb0d5c1d48ea514613bde4d5857514813bce1fa83da86070c0c1974e77907a108473b4ee5879a0afa3c0c7810b7d0c4619083109dbb17dc34e4ed1910e39fa1abc0130022003c1ab89ea9d931f5c04b4ec584be10cc1d24cd3806600c46694ebf8eba0f7a75bc2bb0ed138560098011001e18a470a89f29d5f205c5118a1b004618c431985970daa1b643bf82111a7516762ce836c9d1b1ee47df4e8983ca1192724c02d00623922741c1c903860f7a726c1c502a1392619682a298e71e143794a8f887221aa451c88119b50d5e4518a31001e00440098a8f081627bc1ab8c73147a33a42ef8c909c831aa4355889c9147003c0088013114627bc4458cdb06ad228e1ab8c73147a16c419880130022003c720871f11461d143a887390e9629344dd89d9004208640ca8773186a29844e48c8d06da22047d14d9190d619d43398439012d228e1ab85e31c820d5c0098011001e20b47248a291c9a28d41d48a2d114622543a3873b14c236440104e49875e3924516874714993936017802d1fcd39260098011001e0ebc5168881112a1cec5308d899b120082720cc7706ad37f63a58de49be31a7c413869a9bcf225c6f2c5f51051377639c8a509b9f1c4c6d4c7190f9e09b21abccd106ad36562fc83c09b2329346c4c19513b135f644b86489a9b15b406b8d4d1aa5355e39c8c6a9aa300cc016806d120313bc48084f282a717ec0a94d4f8fa2025a699c4311bf934ae2478d1f891a2f821abc8231c2a28f4007801100260d5c4f78ce98c522922669c7710ee61bcc526435799a6222c1ab4cd38022003c009834513ce0d3451c8cd314c2222c41587510001337e3e6828099b3150c30a4cd7805e00b40ed811902a1334e43a884719a636d421b882b105a21ac3f7854b19ae336408c814d012e0c0c2324cd9805e00b41d28151061a076c04b4cd780d601a40078e9b1da20e942328751061a0cba669c87506af212c008800f08160fec1ab4ccf8fa621aa639c8230bb2388a634c40b151d251e51280130022003c0818393128e26146a98f970aea27cc71b89aa98cf1f2c5284acd8baa2b3262fc7910f1e01d262bc24b0d5a0e5408388a498a303b41bd4c3d8b7e37843854c03890214ec2644bef895a12bc5e54bdf8822104c03a4aeb9bea2072519ce371096211c20184050a4e01d2515c1770c2911de23b84c8943327343844a158726272e60189408f570ccc39086a71b0e092c4df8c3717ba1c241ca839103621eaa4d3c1b70d3525f611886ee927f209405f8353008923b64e089de91d337fc49b86d710320da246dcc3d0da9235611887910f1e0de41be81a100e9230e41c8bef169522e65638017002a27b2458c6ab066e249a289c21317bd11ae35d8cd287170fbc3bf8844859b1aac19b89a0832b20d43b986a70e421ea445c885707161c1c66f89cd1ad600ac28b89c1181e278461a884518121f8c0ca82cd00c214bc34289830aa90e2e3d4883511722164458841710ae1c843538773007a14cc28989e113be37fc6b58c0f186a1b5463488af108a11ac11f8517032a0b343c088c312e6) (ReplayFast.packedGroup 6 0x36265538017003200544f2406d904601b2601c4f3180613ba6b4c0c101e933be1be80c1180128ce11f829b1555003e0078a3297bf003c5ef4475801e11d23d0c00f0f41317e0078c5e91ab003c46a493f801e24fa674c00f1c69335e0078f9099ab003c78f4cc9801e3b1a662c00f1dbd0236007808c994f003c750408b801e022a020c00f00812a6e0078a9a811f003c0474043801e010a644c00f1d71011600780449517003c5454c73801e3b823cdc00f0f3531a60078e46985f003c73e4c01801e38aa02bc00f00ad2fee0078c888f3b003c3ce4be1801e30ba03ac00f00e92f6e0078bfa94c3003c5ed4a49801e30023d5c3a90f55241648285ef13d524160078a49134a2f6c41185a90342241252cc83b0c96215a52ac5f101e129264238a491099294628f850c949b0b5c7724a49801e102c22783fb153529160cd8180947b1dcc61a4a3985aa0afa424c849111627aa516c19d08c5212620588491453003c4d28bdb0826241648289ea8e9b003c3a649c583e209523d1c48f091a144a10bc5bf0a6616f2108cc35042e0842177c24905de1c223a6c8911e3d08461088be0878310ac5fa438f801e010c020833106660cd44f88e0d13710d5e109833706d9025e2fa8d6880d71d344194031912e3312016c6bb0f9e3ada011c1bf0251004e3f9869e80231944680400f80260044007802d14c200c44f5801100460d5c21b839f110232c439c826f00670c34435403186ae008c0168a61086e0e840078a591102271472e838e805b025c0098011001e00c44f58033149a004c008800f005a29146c44069832a0082018c09700662934018802306ae01ac0098011001e26ec3d18021032a294452c8ea5078229bc4f38a3d153e26e42158cc7073e09ac1978069112e33a23d1c09714b237dc2f785f519d228f204bc0130022003c4f7809718d627aa04bc09714c20044007801318d2279c0118a590e961d4444589bb105a178c2fd805d0f4626e45148cc6812f008c1ab84371b6a025c0e383a0812f008c1ab84371b6a21ec1cf886b061a025a401c46108ba200c44d464d8aea1932514c02300d600440078129073a02440dc826f08ca1ccc19747a380460d5c007806d873e0e8c21a812880d301a4007883308ca06e4036464d8c9616f21c7ce9b10d90e3641d864b10b507562ba863b0b7900c60098011001e00c44f9864d13d500c6008800f0026296475289e700460d5c0188a61086e22041d0838d13ca0ebc51681d5038e21b21c6c02306ae10dc1cf888119ae0754435801114aa388a0eac02306ae10dc1cf888104be21b443580978a96025a018c0310022003c0098a59004601a42158433086a28e40c0809703aa27bc3148621149233244d541d590a2004400780131d4a279c445882b0ea226ec1d78a29071e0e32018c011001e004c52c8ea513ce00c44dd83af145207544f7888b0f45075601981d5149900c60118a5906ae00cc52680130022003c71e875113b23924010819518d627ba016c023005a00c4343c73b0d0d311e4428cd4946b152c3b341a98fa219bc43941a7834e06a442d499f84de0c3451a48eb823a331a019c8eb0065177e185826e80db053409485df03cd00ce008800f0026296475289e700460d5c03689ef006629846778c730042267c623871f0e8e1cb44dd89d90f5201744dc842b073e08fc1378095061a0c1465389ad0ede0f8c306850c994f1a9438483db1cd22732019ce1514b200cc0188ddd194d388e186826e9bbb267c3968e2300460d5c36f8825073e004c008806d04de0254186830510e637743b74e23910238fa70ac43700453776304850c9b03079422e4c738d6a31ca677c0130022003c41a8cee9acf16044d64d5183be1a6a4cfc0330062267a677c8eb13dd33b619f8573134131ce019803118e5334e0818f96988f1dcc66986b514991c5e35d871697a317242754bb38a661c1a52ac7d51d9128d618287689463319412a4a258576110c1f14a23842a3f6250dc73b105d195642d85370ca900be15d83e28047004c008800f005e296401189ef14330fec482c88b1095008e008800f0026296401189f30c9b17bc32643c180260044007874b0e723622011ca59004629343148c471491054e1258a18804700440078013006200bc52c899113ce054c5308a350666008c4e48c8d120a26ec1d4821906da035c1e04905802600440078a45004206545e88a50804729640a98a6100460f060ea8a28871f17e41e041d58026004400785fb078237dc0108d51032a3772011ca350022003c0098031005e29644c889e702a629845188a5117a226ec39c80230ee21dcc52a87b90d7628943b4402386660eac06b821906da24cc5ee80ff126e280449d8ced18c620d45118a1b00462ecc1c581d1048e0fc4314863111562fa44828bc703aa0e3c29b4bd18e7618a46f38a489767004c008800f12662f741ca80f9020618a431089f5149226ac2ef8cee83a307444224a31832a29545188a2d148b1d347244a318d4e035c1d5883506660864391836d12663abc4834a2585761ee41368714836710941c981b310b528563be85171d59259e1f7896681ff109407f8392933f1ad4378495f911e359a4a3c5830b590fce1f988ab12bd00be01780130022003c4f5402f801e0044009899f13de054c5308a35111631a44f38a151492)))) (q (q (ReplayFast.packedGroup 6 0xc345634eb9824a1732563c063158d03161ac80c480bb09dc02e427f90a209fa000c359000135361998d4c9ccb0d447324eab80c6066403a40c584ee031202ec85100b91e8e01487a297df00f45f7427f86b209fa6d5c8391b55000642880009a9b0eac6a64db7813a36da637c47d18dd293e5278f6094871c9c5214979907225e271dc54b1d8131ce40f8c72941720e45054df98e4640126d8c6bf1d95369e41e8eaa9b4720f471d4d0b8d863ae2678c7cb1ce912ce16284b299af1adc79a4a4d860a3eea103c207149928e60fd8a38911b030c446453b89de14ec2794c5d80c6005c00a801913b131166858bba8047030c0114bbb80c6005400c801715152b5e588826317412b2e0318cf0958f005c66b4abb96ce2ec46098b7680c7018c5658ad718ba2aec3a28bbb158e20ac4458c449b43204442b46f5841a122437a4d39868a3e4269ac41d1dd52f2600d822b18012b7e1ba882495b717046278cf295a70d1408e83a281e3006c0784aaf868a3004557801b0bbd2b3e3d38df8957f20e41f581d0956f035c1d5836a95671d1c4e34aa78c8a3402519c0ed06f9282e1f58844938f17cc41749a586aa209249fc72f0e2910365438d52814f22047944063938e2b7c56b8dfb00c62a9c2fd8ad6814b03e40ea40a383f608da04cc40d09d502262f885a8810f0af43b4408584b60e7a033c01b01ed01962f880ed1cc1018e519806715b62eec56389c715be021c042808900c60f9430e8ab31e3601947fd83eb1e7101966d38d3880c728cc0338adb00ca028c60d8a03013221145598839156e20941a3806280cb271c56f87731b462b4a031c063138e2b7c5198bc880c7271c56f80671466029c052806500c63c7a3d5c7730f55019e56b89c715be28cc423884b127e0f943b88067159e021c042808908160fec69a8ffb1c3e282c4d24ab397762b1c0438085011218a430e8f7715752aae3dd8885147b10c443540a381462b4c4e38adf15ae21f43a589c71b422b7a051c0a31467271c6d88ade81472b5c0338acf1f462b6c3b98087010a02245558067159e3e8c56d87730e4228f44e38adf041a029c05280a31a6a264441684651566119c55b85e3082e0cec1f28839157e21140818a011ade0e4c1cb827b14653e8e4e38adf15ae21d442388290ee2019c5678087010a0224555cffb1b0e26963248aaa927f021c04280891a6a102c55983ab1ff520a62058c0c80cf019c56b47c1803607e46004067938e2b7c0338abb0e722eec563882b10ea3112054c3330729019e56b86c5138e2b7c04c80a90146021c03280670e721f042f7882909e613c443a84970f4a1f2c3b487151f76269449f85a89f4322046aa4f9d868a2ffa3e0c87d0f813e6e35581eb0dad3e4621b839e9f1b25bc2484f7f87f621324e3c9c715ad1bfe19986fe9bbf007407849c7938e2aec2f78f7f159e377c569819519022b6a7c2cd6d10b9377e44a8e211bbd3dfe4e38a6f157531163148ada938f3dfc4288089010e02144e38adb188a3fec44580a7014a119c1fd8ab710561d4413f4f7f938e2b6c7bdc88b1fe9271e5dd89c69ef31a9c3844f778b063c6a7b6c345073d3dae0fc82369ed31ddc4604f6785460a840fc823a9ec70be45e349a58112019c2c185870b0a143461689a498df127c6374f518fb21da278bc01b0301374642d81b10b7935fe1d08f1707491f0605480a70f8235fa5ddcdd117753d062c788249e67040432985bc981716446054d5d941e215a69cc0990c1e142c69c4c838a16183a5ddcbbb15ad2ee63988bb8977717d45dd481598c62f7442d88151831026604c8ad6955f0df405d8c0094c7120c2644a2182fe0f8204ccf331e8217bc35d809915a61b147a080a90146019c7a685e30e96298a04cc09914422b6a531cd5d090613b2510cf410bde2aec2fa89c78c522b1a04cc099188a2aba04ccf410d76178c04c86c1159e1b147a085ef1aba1d444138aab1b0e1dc43b9884715b502663628f4114c6026451089c71392320c64685ef1576178c2fd85f5157e2a9c563856d01ae18ac314859f15b61aec36186c1134a35740558751104e1e8c555884b075e0f941b84f418d761ad45658df715a620b4567888115be06547a04f4d88fa12a27a0c88b15b53cfe0bf86149b4702a40538da29e732adc5e4c0a7014a2f22799c6b515953cbe1d48a0a9e5727044cb4f27866a0ebc5054f219342250460c4f1f88ca10c420a4f198aea3c4c1c64f118d1209b2786c4230f622172784c5851f813bf611f87189def056c0ac80bb025d3b9607685a888ef13c423b84f29dc30cb44034e158e62385276fc40f14c12a1e40d8a868bbf0e8c2ef83a09d9300740794eb9857a1db21ffc37d06f2068475c43fd87fa0ffc03a4ec786921ae41be83790dde1bc40d085271d730b9403a4eb786a60d544f84eaf85760f6c187876885db0bb442f4ea587f205dc0d14987930e284a74ac5811d293a8635c86f29d2b17642d2457d8af615f273ec34718a105a630381ad031e05a2734ca610826212a72ec5670bd21a62724c2610e29391e44a8e4708c2075c03a4e47912a0cac22f4e3789721c6271ac43b10d938ae5598017002a00644f84e2386961aec1a48a8b068a0d1c140852108f211fc389871d04da370c70ac7370f4938362b388990d45377601580290db933662c18cd90555) (q (ReplayFast.packedGroup 6 0x5a870c05d1651437e1c48c2921b6005c1878766a1bb226440550db8392070430943898712160c36185090ece41cc30750d9a1a2435e09b8b54a1a304dc5ab8b4d169e06545a850cf869e434c077822700e9432e0cc8180946b150c51a491b866a246a1c4c509071142fe0ab8159033a03da80ccb630ada2dca2a6d01916110e2686586e90d720e2485f90cb0a9a1ae48678a3521a143565fd884ca1a7412c1bc50d1812a024c00d8613030201bc0cd819709be13743a4869b065e213444d8466a19f1d04865454d8cde133c26e87d10a99433685b8b5ea19742fc0498c290036007c2548071030201cc309854b1ff143265cd8a9d15b22e8c5898b41165606461998190a18f2ec45bb8641172142e685c8b6ea18b2e2c3208b70a1872b745508b15173a2e9459687ab168543065d58b730c822e3285fc5091a1542f65ba8641171d42ee35f8824a17319045c450b78c522e2285acc291a1542ce32e81bb0d3501a603489bca1630ff47f050af838a06fc1f150ad837e030c09750ab80e201cc20a4c838b1e320a20dc41908362f1a854c231070141d600b907487cf22641f350a7864242962198464a1470cb439b82a0881b265c4a0840ca1431254276851d090d427e03a904fa096413a84ec2231f95343e2b38d0ea13717a47ed5099904a0d241a58044a12f20841be5095845a0e02791c6b30e621c520b0c1611e45424e61484eca1230fac5058d150789423e1a7808a9fbf175c7ef508d84be0e9a649c73d1925422e190829aa04f1f54813508982320e92843c4c500894216760871897731acc5dc50838d7e1c743e187c5002d4206262871ca0ff10ac1ee507d98c2048c82e507b859238f283cc12520dd41de6d985d70a7a3a5a83ac015003227a2839c54b03920c3c00b5071886a2b2c1a2843308ea0e8a837c7cf0f9a11d2836c7c30f8a11d2835c909118941a62859000a0cf0d1471e50658032005400b89f489ef11a427b50638ce61f444395061868a3e9a82fc075094e169282ec6bf0d7a010282dcc0101e641660378236a0af0b6c197505584560df2829c7d50fae11d2828c23307fe1bca0afc65d02bd0fce6bb8d4d0c5218ac313821b07e50bfe17f832e84131dac3b38209057d413e074837aa09b098c1d1504b8812101c03a5047a08e1842824c5830556411e30781770a0601d26decd6f124e1ab46de5045903e1dbc16c8a4ca087163c2c889d89c43225471050418bb2371281fc403186533863a88ce0a07b01b412d80429c1317bc3a58e08a0770894378503984460de281bc22b0de540d615c80169d9f21ec66a4411a06a10442098ecea06b40d43d0884ca06b208c077837ea0670fe41fb80749d9f207c03a87a11d9d40c615e820aa05f10ac1cf4e7d87ea39f2816ca6110993fce1eb8ff2a0571ef43df80149dbf0384044406380c63b7a723c0631c8d0ffe03183fe9cd3018c7344ec780c63b1a3a6c0630e99003e031800e97bf018c5ef47a180c61e8262fc06318bd27fe03189fe91ab018c46a4ce980c633a266ac06319a933260318cc8998b018c662401780c6005a00ac0630029006603180188f37018c3cd4c6980c631a2617c063185d015e03180569a3b018c68e4bfb80c62fea3cec0630f392f860318be0809f018c0274c2780c6309a03ac06300e92f6e0318bda94c3018c5304a4980c62922814c7350f86409e25e8716a04b018c56380150032005c0228716a047208c2c2858720430df41118040a03f0b8411d4fdd80c600647ee4e1b80c619bc3388e1aa03b149c2d6501b80c608c44be86f10a4e0ffa80ccb3704962e2a80bc58d024d0ff603183fc9e6b0b9417183809d0b03a4747495d80c61ce427684e90bf6013a380c06314c21da229ac5cb0ba6179409340138fe2004a177c06300321c02164c06307461c6479a87148363072474241918752092c39186a704321b644df89c9186e2f7445b8c8d1ef21c2c1c8839505de0a141b4836d0a6a06c416481911c32257280ac8210e323a4c186826ca02717a42d4501190ba40366b68f789f0b1ea47c288aea013401c2c8858f13de20d44f45007a00e2ec441b8b86a00f20d441d8b84a00b2ea441a8baa951f1f4c54750018eda1d9c18482be9ffb018c00b8015003226e27fcc7670ed61b0c7f9c307057d1006200884a9fe3018c4458cd480d7225403548d38a8211fc286415f80c6140c03a81710c2103465f488a101a2057c46949238e7a248a7f7c123074d3fb61128ecc9fd700740944fe78fae21ca7e3c1bf1f8d3f961eb876c9fc70c3c18387689fc305dc1f04fdf8976172a765c74f1d953f6628e85250ecd3f5e44c8ee08d43079435047c78f8e21a2407c74f101d0486090808a9fab28345e94dc1883a0cec6e04fd1883a0cec1cb4fcf8226022a7e6c195164d1a46031869103c630bc4054fcb84ba0a7a7e4c65310b606c42e14b0196320cec58b4a7996a22d345808b4f156a2cbc53c87aa9f8f030c0c04fc580c621b479a886888eb018c00a84749f871a9c7e14e078d4e381a7e1c7070e461c8458742a7854e2d743108b7a9f7f045c07b815a9f7714e428e85689f5330a43074fa784be0e7a7d1c1c71d813e462238cce980f19cc60349cb939630627bbc063002e006400a89ee9ec3132479cc4ef09e2148c2544f35838a309a78fc04d05453b2e02682a09d83) (ReplayFast.packedGroup 6 0x183c62d82bea0df074c28890bb2212137c267906f19e219fa4d3c9a7103e160c2c884a909ba30a4038807309be1d9c3b690011786447c859c65d216544ae3148b8aa23f160c8ad4bc3830240d42a58612934f447c5e1865d0c22137c26e89a69787089c88f912b1786186a89ac76706121db25e1d11f226a196485d84df09422f0c35d87cf229a1da415891470b5144d63079109185144ae32d860f0c22137c26e8c290d3606dc884511f844e44d439e911f0c353ac675887a9167a369c5a84eb1969e369c59d4069802a3ddc62e801700d241d215fc4a9185201c4039861505163f1c758801b0b9e3aa433f876b012a0afa88fc71f0912089c89a873d09be447c26784dd2256456c3388b531732386c5d68ba1174e1f4c3538773229a1b542d489eb1836039c5018a0b1651457e8a6808ca2bb2ddc5b38b2b17da2be28adc1ab17594566110820aa2af02443ec9148a27f183c28485a9221244fc8aac0910fb145063e982b10ed1423e1a8908ea27b1dcc505511f8c22183c26f8fa90942138c2d49109227e1d7c0df81b7223e056468d5135844e074c3a984cf217644d4678ccf11cc544d63a986bb21c21d8c74389ea99e31aec2888d550ce221846788769060a2eea837c6bb0a22172c630866d08ea41bc3b4871d0562293285dc6bb0a2212a461480730eda0a2c81a9000a167184c34d81b703012f165e28a0a8ff308b41bc47f79672065459e4763869242ea113c1d3044e207c41185830b2212a461480730e9e1d9c3b687f720021eec3fc87bd03f640d43b1865d22691d8e874846503b63002113d14121660a2c2818c290e9e137c89e87f90ec6454c87482270b51454e0ef8e0c844f03bc073904b00ea089c045513da1660a2c26f85030e9e30a48a09149055616a432e90e901de039c89e515187d60f1a859d0b30f7e40ac3de914b802e27aa859c4dd099e137c8a0914b094244242d491430a1245348a7867f113238341df90b2a29f173c05d8c88a29b1b0c81a8768a29712a4614807100e6183c30a87670ed63ac406186c3057e173c04a832521ba19fa8a4c17102f644f689e8074a28f01d415f80e5011945162e7882502461b0c02051438c1e44dc30a51418f76074c442886aa27f18448848eab017a44f67cc808a9c3f432c1bf4b019c3e2c0289dc3a1073e01041328474a273107459851378386432a53bcb55083a2d02520c15b14ee290289ac4df09ba1a62899c325101544c615a876ca25f20941aa8353191144b65bb8b2b16821bfc57c512b8cde1f4447d51298cd61ca2433c34710cd449e3b4876d0a121f62892c1c508e9448e88890e0989b313400a5121869627aa88fc8251d460d2c045511d91163d1a88dcb670ada2dda88cc3490696322288bc08d221944565a28b6904fe2c6a889c9fb18c621645d750a9a09642a2888c34521a543b6105808c9fcb21ec7a346a1910e1a824e7c2b3002e1b0c4e74fdd868a29ca5e1c017002a27aa432cea301150e26825837a83a7074c3708fe310ca0e245e181c9220e1d1424c89ea978743b40e9486787fa0dfa0e9c86510ce160c5e1884d080610141e581d300e92f0e5e1886721c621947f29111220e0e2424b89bd011e27a44f78fdd0e961ce4010819518b93f760478fdca22310b44324fe590ce438c43283891906302c82482ab011a26f404782b5079621347bb8bc313d23f943b486bb18ba0654010874b1fb93f96046808f221e3f725e1c43110c9219e43283891852436c79f8fe5178643d4433854b0032023c4f5910f8e961ce43ec50f58ece1dac40f83d70c292f0e1878bc301193f963078613103e3f92432c8650dc23f8c1c490f51c761d140e48015003227aa886c0151fb943d643290ed8dc23f8c1c48c830e8a2a4c4f58f4d8b22278c00a4a938382022c2c8861090cb3d341c48a9321c6160c8848865002a43b466c48659e9a0e2454990e310ca160c26f849721ea023c65380311fb921961c48a9321c63d342c18bd900320054884886509be20b44f5510b877e01d2884c5830c2243b68658ff989be16a27a6c3891526438c2c18095061e0c1c1808fe322122f0c35d8503011a137c26784dd0b52432c07380bb01ca0aac6258075087219fc7a6875104720b9c44b90ec9e9b4354180830f21ba186e5cc8baf175a186c5d04a939852436c8848a9321de183c71d854b1e9a01cc7fc4a9398522a4c00c86150952207c0399000a2130c3c7748ff8a20f00542a18f3f8b223cfa882d04b1b1b0d2c6c65103866a4242870cb53175e43845885101a1a6147c87b90cb0c2543fe5aa8bb11626017459550fda0960dfa87dcb5316520cd41e250f9a10e173a87bc34506f943d63348019002a3222879c3451a1943c630790ef8b1e16440474a938032005454984a8a1db113435150cb817a432a875c0c3111a432c0ad50df8b1e1644046461b832a2e9a113c22705cd0e261c4861b21c6437c00b50e38392070415550df8d863f8a859c1e300e9186e1c4861b21661ae437490b521be0af43b4872f0e821f6286fc35306160ade15b820aa16b110c2228016a16742d430dc01f003642cc40f86e1095230a4038861b0c1d42ce1c484dd09be437c374874909461d147f18017216607247f180170382184441190e321a643a609b8b52a1cf3a7c41e8b54a1cb216c42c90c10f524312871cfe30876))) (q (ReplayFast.packedGroup 6 0x137c3a885a91376033410c836e879b074c0fd91a303221eac1e68f3f134e33de35d8f98879b074c0fd91a30dd206442a18df30e720f3441247ab83a607ec8d186e903221b843968c15079a26b23b0c6e9032207ec0e98c47109a1d846059047011a023c15a8cad1a66443a3b0ce5b03a607ec62386e90322089c7a88cf1233a276401089e713de1d143d586151c0220841ed87611b210f661ec876c8f5726f44d18035076e182c1ee8cf70ea23adc3d589ba9ea3396c0e981fb188e1ba40c88f5123063cfc30a8f990d763806700876ca307182c1ee873906aa3e627a8c7450dd1396e3a586e9a30e06440fd81d32332468c3748e5b1ea2269c28f91a31d9a46744f54e5b83a607ec8cc91a32306074c0fd91992346467a374c6e903a607ec8cc91a30322396a8d1cd0b0c1636b272dce5b1ea3460c6f9c8210c1637ca72dc9a70a3e269c305913f07c60ad41fc80748dd307ec0e986e9188f0d4c72d46e98dd2133c26f9199032207ec0e98c472306147c3058c2907ba0f7c2d48355056a453c653807503c63832766c9a70c1636b460a83cd07c60ad415d8075034227ac7669106879b0d541e6808d1ea146868c0919f8c1644fc1ee46e98e821ba28c1cf3f13d544fe1aa89ea934f44fc30a46e98dd21b848cc9187032207ec0e98c15134e460430591831b5b0d4c6d64ecd838e032a4d3c671233a269c1a98ecca33b19c41aa817f144a441a766ccc51d9a005a8ccc1fb0322411c15a8c0b03a646641ed919b86a627aa8ccc1fb03220fdc823518783f6074c288802d230e0d4c15e8017232f05f41f15195832207ec8239193880621328c3c1fb0d7606448c1c9a513d544061a989aca087151c2a5871c856f1afc15b8267002d06460fd83b7044e074c244881f1046160c2c891010e72460c614874b0ea2342c89a89e7008601044de80351346023c0459043004226ec1d38e2b0f5606428c1c745220145ee8bd8b62a20316444f581fb03a6342c411860d1b59089e26f82269a073224653422783a607ec11385830b5203bc1a384a107fa30cc03a422783f6074c8808f3f1a06089c8c3874b0e72460c685919193e627bc8c6c62913d9460e79f8d031cfe460a678c4cf03a633c28c3c1fb03a6440479f8d0b13d5460e6858f98856f0adc00b51818ece44d43ec422783f6074c113513f87a21db2113c6e9068e128c1fe8226a2030d1c28f8c2907fa1ba4113c3db1b26219c15a8eaa83f7089c0fd888b108d07ee113873903f53a9e859812883f7089c3a581fa955f025475341fb955e46048c182270ea207ec86c4f99811a023c0458068969b06545a641fb83f6128426f85830b5203bc03a80e7099e2abc8c1913f1f323a8c8a74f99994e3aa47cc426b84d60e7a557c227006207ea15fd11f0bbd07ee8c09183044e1d2c3a8873903f6463486c41fb844e460439c87510e96138c26f84a9099e30a48c181d3231a07ec40f82bf0c1d07ee039807118522abc064910103f60de2880cd97226a1db42c485911472461c6004aaf985232541a2839f21663dac8808aaf231f3aa43b3518d844e137c648518b883a35cc5e9518995fa35d458b4d97a26a30546cb5187905a116477b90b302b12c662fc8c9094f329e458c475f8ebe20928c2c34521ee20940ff8a72a307089c26f8dfa83f708dc0fd876ca3031d14113517fa20a2d828becc5b16ed45ee5d491798c522e32882d12b1745032641186150516032273fc87f1cfd41be882906f21f945de4119118a2eb046423a49cf8b12195c3074227844e273c8b9c84d09462fea7dac56d1f692abe1a28f4f155d45c65638475074945b60618040a2cb2d548abcb4b0c522d12859c1c72165448e85e8baea16706fc3094fb39f662da2758ceb110ad273e1138741044e1cbc4e74ed18cba184c0db869e9aa303ac2d449cfa2ca3b4411386e90dc2074c3a484a31aa2226c8ab89cf216630562848c14a167074c11386e10dd23b448b291230e92354444d84a322ae273c26784df216619fc41285cf1a52045c020834921c142ce11386e103a6184441288cd01912f0e751808c939f208c2c8916b21da02542848a35139e1d9c3b68bc30c260cbc8595157812602448ab87d905be118c0eb81bd00ea18447cc916a9aa3089c3a48ed10dc23544412916d22df0d2c870516da1c241be1a489ea9aa3137426f8d51044e3b4437486e1104616448b590ed0a1219648378612a2d716444f550eda06a43b28b4c04100860e92891ced1044e1ba43a484a32245459e16e8414a2cb3b4411387490946412c87051638a12196430750ed8ed23b0487687d89aa319746a85151878606b40b5514196e2354c5794ed1844e3f9476842cb8fd60b2c3f148a9878e22a41e2511790724542768c227094a3b42874c01502ea450403a48cd83362332859c19708c53b460e98ed122b541be0c0819709be137434d4a2d834228b2705ce0b1589316e5b6862916b1269e3379116844f089c4d3906f103e160c2c8884d09521374614807109be458c049809121661d9c62d87d908161cf48744c5b98b6269a10ed06b0439458e8378583095201cc0388c290b22207c3b3876d178640028b0c33b167d36c65dd8db1151541be4d3906f0516451e28190d4a177041c5f7506fa0de1d344d3506f934e089c83784df099e42ec25090d4a23f02ec02050bb9852) (q (ReplayFast.packedGroup 6 0x212899d033235d43d61b0859ea163396c8d950699ef20bdc42c4f278b06169272dc77f07da33fa0e7c74f039d2856505916491f70e2c46047618d8627643b080169007007c36090688ff70d2481c47618f7e4532173c56b0c21088611082b305cd169e0f284668a3f140c685446da31a27ca1dfc347216201d20e7c1cf0f0e0efc5a98bad1302073c3fe87fb0ee22e64617846d171e04dc3148ff916c911b65a98b111742078c70685f715ee11b459483eb1e4d11b62048466877f073c61787891cb5073e3ce8bad106a26040c88b111732073c59482191006160c47d846d16a604dc1f583350bd20efc2d38a0f019a24dc1b7446d9302073c5888b991652200c47d91bb0b2a2eb441a819117421a9c56a8a570e3e46f48198b8f0a3e283c6ff87611bf218bc50a806112de1244236892706620ccc8d7842b167d23ee8dd81910c7246e409b912316a623ec81991bf188e43d2401cbad16ca200c79250f58b1230544f58d1f82fe0d546058ca507c619b415d8014998b1b0c1a98cc49007073c4c08ba110062d945948bad106a2e643538b110e3e46445ba856d077e283c6ff8df9233a347a1dfc85b077e03145a94d1f96522e645d086a715aa2a6452b8a0f1bfe22c44938761067218cc68f43bf8ace469c819885710b61e9c20b90dd077e468c8d78325080a44fa401c1910c72200c09b912316a6162460a88fb237e302c4f58a139a16311c2819032900718e42b391a711320efc3de87bf221a077c52241cf975a26040c88b9917421a9c5888ad51532295c3ed871f226646ec5db919f15ee2e3c87a8b53238202b45ba8803141e284c6ff8d6b136e37e48d6862f0aae18b40308be91306073a2abc7b3095e1c1a0e7cbc70aae073a401cbad209620d442d8da7082e2cfc1a28edb10060dec0f381b9219e024413783a4a383467c2c186392246175c60a85ab01ce3a8c37050f5a37646c48df85090f7a43d2899cbad16ca44cc79251bf885a10bc88648fb8f7a157425d88faa267159c44c91bf0cba196488687bf226546fe2b391a7209622648d583bf06561ef43df910d03be119a60ac6c10a16305272dc1771cb53fe62c1907f01de3fe228fc85710b61e9c20b91bb206646bc28f8c4710420d5405690490ece142c65351bd8322467a8ddc7890a06158c2508528a373226472e51b7802e26f28dacbdf109946ce3178f30a3630ff41a391af87ba0f6c0bb91a8a34f1e240c891a6a2770d1425d84b720e2399489d4a678d82299a8d6c2490f6a3de21dfc567113246ac3c583bea35701d40f18a44a3530ad403a51a78f1246828d2c03d00761c2a8d0c5030a51467e2c185e90b4935e638f84891af20642051c2d501454676247877d0da9466e29985b308e612c28ccc8991a1f079468751958ace177434c51919132159c2ee86570d31461e25b8044a30741c41d0505180e6414276cc0e7128d34ce76c87b6930326043728d330d6a1e34379918316a61d348b58136a30708941179147200145ae20587b69db30b843c686b504562f7c2819000930326045d74bf78c6618c446049818e9226043a08d3316a609fc59483450d6a1b948938cf7057e08cc115900113d6140c03a80e31db126063a48b3f17421d045d387a90e3e34cc5a98bd3141e35ac72f8a111b9a28346078d6f083a2eb456a8a9914ae2c441258fd10e123bac38680f90d5a0eb42558af717ee2dd42578109020e2fbc450889d062a26044ed87e50fd6146c2aa4bf78b122fda5dbc5f1176d456608a8040857f0d14379837d0d6e1ae415f51278dce1e3c1ff4f3f8d5a1c1a5dbc583176d09964cf8f3f04ca449a883c5d309ae1732876c6b51bb141fe2c180ef0b593d462c88dc89bd7255c50783c310b20a946f54f3f8402267a766c3eb066a0f0a62bc6af18ad1b9637281909d6f40cc7004d339a6639fe62f81770f1e396e8198e5b0eba142c1f08a212335396e79f86151046163c1f082bd13d5387e823861310461d741f04e01869a41fa6c8d10718151f1e33787c69b0b0f542828616887f10fc21e801694430d545104d3383221d0435a8d911a6533de2c78cf69a67361451a8d331fc607248864d918d6a0d4c68582bd19e2140c2848769045201d43ec81771fc636b26c2cd850b1e45aa6c2ccf7181627aa699ca352302142c30586090a0636b476691a099ef142c24387670a924602678cd0b057a082c2848769061a1f6260ac4b7090d291634f84e50d39269e50e89a70469279e2c785910115276628487bd0ecd0f3621683cc934f0b841ef47ab8b1e00640be86168ec32e845888b991b0a2ca23afcb0304962cc2374c25922b11b8602280410ba1147e81982b5188e08e4195903305cd101632c865d00310f4659b862916610f3e1a383f507b60bf422f43cd864a118a1c7ca451c3d06460c8847d08f2074a15bcb1b04322c0a113c219162107ee29e854b1015074e2c7828b182a44d400c41918dd206440fd81d30ec2089c605860f0c22411c8ca83cf02fa0f4417082b70ebe21ca15bc74b0a1207ec1c786c3056e43b21c7c74b0a12023488787690dc233da113c7610dd206440fd81d32346089c2028403108e01d443a88271112147c79f8d02844f074c0fd91a31cb61d841f286e90322089c244871f079a39fc678919d13b200844f389ef0e8a0e3c8c889bd0d4e1dcc36a89c9191a) (ReplayFast.packedGroup 6 0x9445fc80d1178d08a62c18ce8839f0ea459441ab82060eb41ca417b83560efc7f283bf175a05ec2c18b65039e1f443e9910d1c6a3c920e7c17b0b062d945d691d9077d05ee0d586e5077e320c5ec86110c1e140c11487d3221a05ec0b881ce84530efc30785030c222f6464181ab0d6a43a462f8171221a07a621c8872839f27ac03a82291f1106ae53383bf0fa21f4c8868ecf175a073c2c18e350355073e1df8a670fa21f4c886843b034a1e9c5d08b990d4e36ec3a98b53174e2b5452b871f175a20e43b98c830c22183c0bd8171037e140c3ab89eb220e073c03a81e916ea2cfc193833b04420f944228a01140635ac49382eb0e0e15e45f741cfa11e0e8206cc0d9039d299e1df8ecf14cd43a68a490e92219299e1df8bad14ce160c8f05091887210ec8864a679b762eb45a98753077e1844307815d0a06475c59f833b21222ca453391e196ca476631491e1171d299e8258ca514ce10ec0db91a2a1232e646dd8ba7175a1dcc5a98839077e47648484f959f2a2dd28f4c2330de5479e11890f6a3cb2c8c3538b24a3c7221c6884e35910e38d28eecc5f0eae47728f0c88710d1250e3e88942a3bf057c30751dd82e2184a8edc6ad09250b5616a8be4a3b3105c43950bd8d6a42f2874d14d21d202328ebc43710e547568b88119192947160dd81c502b1406611183809ff340647fc8b3ca37f423c1cf51b1887210ec7bb51a3864e1172881c83922051f263e4843910dd4686605808a93b31ad44ec4ecd90723b32865c2ab128e070486550bd8ed228e437942d98a120b626ddc3bf110a42f46dd8e1b077e2214884c7c910d53cbe19d83eb1e5d42f61df843b0872443444287c6a14f093c44e4ff986762682752c017003226f270fc1e30d3d36462218cc5011932968848c8f8b06184486585ac83a71b0428581d294cf3fe403a4a45886246c2510c58f14cd260608b8040811303ac04442eb93a237343d68f7905d61f92289c2b514422f944f443bf81322eba0e7c0d30f4505b68a18946813326045cc8ba1039e2e9c3d486a7148a2bdc1df8b2915aa2a6452b91c50e3e3a945c790a70ee229843ca818900c605b45b28ca516a620f404c90bd16ea3cec42b85790aee283c5088dff1b9a30d47c185128133160c3d485d7015a16a42718d1b0132323c1554ca58b0641240bb8d91234618541a9850b120905b60c487710f521a9c56a8a9902da2d4c41e8ca50ae215cc75f89bf18c6215c31c8c830ad6387a75fc6a72341387e56a8a9914ae18e432286470c1e1844284817102ea44344f582e903d22f2a652cf3b14ba277c34287e282db035c0c487710d4e2b5454c8a570bfe05dc70f8e010c722cfc6528b750ada227c6a9816d132d32962c48ca50c2a46fc75f50a7a38a06448538583128e3dfc86a85032285429e7528ba1039e2e9c3d486a7077e2ca48e28b651efe2d4c85391d6a34330d43d186d4a14f47147bf90a700e24352853c589032247148538bfb0a06468430a84d309ca47528ebd0bd16ea3f1e2b68f3a9d4b1d348e24a21856a28825e8c305040209d2522cba1039e2e9c3d486a7077e2ca456a8a9914ae26043a991c5148a2e3c38f85ff17a242f45ba8fc70ee21e4c530818903c2475c2f88b650ada378c79d84ad095e2d4c0bb8ea51d6e033459f889f02da265c4e68f9717f222ba0b6c48f06661a9c2b68f3b138230d410d87a31156041c05c88ff182605b467281ad10bb283c42e51d7a38a0efc5948ba10d4e2f447e38a6103c21e54031877116ea26040e78753148a42f45d387a9009a1c7c04c815b02b2215c06680eb0332204c41e8b651bc62d4c44f84ab1c3e1224275853d038e19fa7e3cb751302073c3a991c5148a42f45d08ba70f5206448eb85f11f8d475e5ba90bd17422e9c3d48f271f8f2d942b68f7f16a63cee41e8a5d1e752f464c081cf0ea64714522804d0b1217945e88981039e17942c48753238a01347e34bd18f2629840f0815b02b203ac0cc8ca517a13f1e42683fb17f6103c281861522863f1c0ab51d59f8e173a5e8c5690c2a18446148bd0a14f21348e24f0382fe023a52ec83d1e052916026889103ca17dc50b8a4514ba196432e8ef7214e11d204cc71f013147462f885a48133283c5088dff1ad6373404c40898b0602224eac0eb14f502663f1854f0e3e1a9c3d48d7901310efe8e28981039e1d4c38f8ba1174e1a9c3d4840b23a2102c4268771041a088c36b89bf18c60efc2c7859110910efe205884d0f2a29843c989d5077e43cc5a98bd3167d474e2c4903ca3a30de441191cf88160de41c0834913ab102c426879314c21e541df80e32286142c42443bf82ee27541df51cd8816013442691cb14c20d1407481e10346056c27085e52159472e426837b01d229826c8c35502fe28841ee8307085e364216cc2d9209147261b086d8a38f06545c647298e5212dc73280851f31422e12c908aa07b163c2c8903ca38b073c4c0861aa23306740cf837a9b33366488c51c38ac21a628e0cb63032a2d9a8decb73032a2dda8dcc0b101b5015e447884f08ce078402b51b38be23b920e7c1cf175d469e1a983e0a34705dc30a8543237e0f728cdc30707b91a4619287bf0d21352e3078d4b0c2522e600c88b89ee727044678f7313414646116829aa2d302147329168a31b2d2c19a8b20a27f25dc8cd4085869e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf445a78b4b16a22cbc57386410f5239ac42b43d18ada0f445c58b3b218a4504627891487a33a7c8bc87a916021c0c19d83d08e07283c6728d6f0ada249c31483d115de107408185bf0e060e5a37fcb4516c228ec55c8b5d16622d8c53389150c820cec5078a0d1ade339460789db0f0629f451d8ae91dae040c6a984ad072e15e4853439981a232c48f042e7821e1e0c068882b112e4594068810f05ce20ac4408897026e40f435a8c83104a04f41a78a9b073200fc22982a085cf290417346379d3e2d845b48b1b16622d8c5338ae90f521bfc6b8885885d3035c1d589ca85cf0b9c5aa8ba314b62b645b38b9116ee2cac5a0856d0c6e46dc5d890c7104e435c4fa891514ee1abc5078d6f19ca1bfc55d85bb15f203e4084810717de17ec02688f705d242fc0ed8f4c8c6f0b9c5bb8b411656043c0688637176229dc35a87850dda2b942448af922ba36fc37f4637912a21b43e391b085cf455c8be82e722562d82173c54d0c6e3a7c2ff91e105ce15b43148a47158a2cdc5c68b2110971ea420e8859141a25546078a0f07d618cc3188ace85cf3a7c2ff8a3b15722d7458d8b3116c6299c1f58915141e28343178c0f12aa282c4ed8da311f2247c0ae82e710952c162fd8e60960335145e98b3695cb17ec6574acf92ce282c46088f9123e212a36fd1350dbd01b63c1806d21d929e644b85f91065043e0878a41912e03446f2484b9ade0cec6d18927078602cc25982511fa11ca65af8b1b16c62a7c581410f821e18de4408636821f153408783568c6f0344415435797222e245c591c71725043e8bf854d1096436431b8b5514b62a7456c8b6717362ec45d4882716561a9c39090e7066a27d40878af901ae1ca45a083ab17a6283c5068a11126e249c7b98dcd06ae34dc10d8f831a751ca65b3854d16aa1ca44facbb116ee431c7e346378a9a18da087c0d1021d1ca62c485e30b9a172c3948125097612dc21980688c6f27d431b484b8a9a212c5208b5516ce2e6c5d88b77218e2ea441386a721ce15b442b8a0f19ca35ac4938abb115e0cec7da4a418a9a47844fac62911b747045af484b81a231da036c3450b22163c03690e918011b8e05e819901e51b7e51c876c8a9b03444ba417b908e212c68b8bfb183e14947688d4a81a305ec7f880d0857f092c80840d1857e0344177817a81a305ec15f80d1169e2e942a686e50e8e449c36f800116491b7e2a686e50dbe0afa2a6d18501a22e945a7817b0dc6153459246e38dc60afa3d1c87f184915363a8827e89bb088c60042bf81a247648bf415387520ebc57240d182f61d148c282bf02f61d44068815321b20bbe2f78dfa82a7467c26e8df1055606dc65240d182f60bbc0688589220e178c2e588811f89034615f89f505de46140bd91b702f63a940bd875114f22c0438f81530ee62904440886d10d2105c3d387730d4e1d4438f8839159e15b42a688db124e241c4d085f5238600ac4ab89bf139a46ac66e91a50582462448d8d8715522bfc31980d102c61e8a567cb1d160a3cbc599454d8ada26844e687090c521532520cb4516362c0c7978b3082a71a9c5a88839159e054a4fac2ef23d605ea177c17b0ea20bba4f2c30b04e9209e5d487a91761138e049915485df05ec66882bf230a436215fc17b05de160c15f86e509c6209a4ddc2331f11209e17782bf0dca1b7e83f91850dbd19ee35c867a8dbf1b9462f8cf689c71694865882710d90afe8f782bf05de05ec8c291ed0b061c7c75186df09120644250849709c61dc43d282e505c629046c689f5137a26ec4f289b913e21a9c36a83ad02060cec1258f0b137d1b8e8c285830dc6064425084970f4a0b941718d8d1d463e62371c17b0dbf17bc79342bf85de160c0bd8dd90dca1d1c15f85a5104e160c1a290510b4a17cc76c8e9520fe01d436f822b0de6148471a46df868a177c8f88128857f1b8c36f82be9bb305ec6ec82eea3e30d14048843504de0e7a893c583217b17ac2d24dd98b061d4475342ef82f61d141774bc986922f2267bc6b50de633dc119822b200214246ec90df1b9202326ecc7d92179099635a87470dca0d146ec91270b22163c37982650456010462142ef85de47b60bd875123d947be3a8817aa3db16240bd85e30b9612dc6cc91071d46477e88f8a72a3b333440bd4ff980e201cc28191df1a950bbe0bd8cd105dd2d365a68b5685df05ec3a882ef173646140bd871f16263fe48dbc88110da21a43e891b09ff31a9c5c88ba91762431c87387a910ae283c6728d6b157622bc6ba8fb581f208fc6218b4082a72c3c59e8ff902a50bbe0bd875105dd3a96440886d10d210e421d87d11a3b005475242efa3b205ec1778b57110221b4434843908761f447fe42efa3b205ec1778b9d110234746fd886d10d2137c21c843b0fa2288400a91b685df20e48ec817b0d4e47848f6871f110234746fd886d10d2137c21c843b0f4e1f4451080151c56005c83282ef067635d47da89f2a3db05ec8ec91e123d7220468851e19e5a2da28ecd18521992d365a68b50a19b43348ebd1c1032a45e28c2c74b02f5290607685f3148144e64c28928a1d307e40214ea79d460d148c288250bbe1b0488f4e359e52184c753818103823252674ca0119fd299e89c8b4490e71f4484840d186761a9c2b688dd103a236c4e8848f091a1c1c3848e5f095e) (q (ReplayFast.packedGroup 6 0x1a9431c82c106b204dc2498b9317220f4409e91d3104a0d3c140850b13d9124e1ac862914b62a745d8882715f2215c507898d19ca189c8ae8c13092603f472246378c722d645b48b630f52215c5068c0f128618da38dc3590e9604dc44a832d0e3619fc0e48d9a960319bc3388ff111022a3c573c0150032005c2368f7687730ee44facb611fe244121dcc0470772316c7f88b7687730ee43c0495b96aa1e0c5a647819fe245921dcc95b0f020ee431c8ff10ada27d43148b8d1e162e4a4fac82713e9256e3c083b90c720d645a28b6316d220f43d48857141a303c7f88943222a18de33f82c10c6d250e46d8b6714161dc435a8a348c6f2da431c8b630f522d1441e8857141a303c0e481c71fe22d141ac8b670c6e282c1d0877103a6423a3c0c8810ce219bc3c088ef951e3ff23c0c66f0ce21dec477878091ef2a3c83248ef8bf637ea3c0c6710cde18e47f8917d11021e0443ecf772362333a3c0c56d066a0fac41c89a1103a265c6468f9701f218a457788b91aa6043459b8ec516111dee440817b951e05ea1dcc79d22ca0ee420dc5fb1bed0ee61ac83b908351bd644a8ff4883722547138136877318e43378671077241946c4817b083638ac21b9170883735341f5879d1eed0ee621c83b882f7005400c817a877321f488442c18bf601343a88ee30cfe071c0de88f683a33e946a6417b802e27ca09dc5250ad104e62bb84ad1ac1011e08780d117422c040238139174e2d4c2ff86a7173227fc5d683eb0d5e1ab4408833516ea2d942b68a9915aa295c1ac813b175e43843d4805d10962cfc0bd813103a21dc45058a0113f624dc631801117fa2164210879711a222844a680d307660daa0e8c5ff0ada2b5452b884b167e320c0f285f7009a1a6c7308a170ab6046488f8475229a0d3c652417b86b243848e98ff91906458c30880231d8a1f64886914902e2317a09dcba716a6221c8f18b3f0276079476e413b87d60cd45ba8b650ada2b5452b8af701ae2adc08183ab1a9a0ba449986310c66074420c89950ef61e0209cc6a50d4e2e647978baf0f0a22645a989ff175a0fac408833516ca2a6456a8a5716ea04e4499893718c637ac0088633082e03143cb863116222fa419682c108be0ee4232819f00e904e635286a717323cbc5d7878511322d4c4ff8bad07d60cd45ba8b65027204ec6878af6827326244c68c71140204e2023cb01021e011c5cc89ff021e011c5cc8b0116a60cd45ba8b650ada2e845d6883907d6241c40e892713f624cc4ad86b502f62ebc4228771027105ee35a8b53066a15b441c890713f60fac0bd420f864e08bc78f417b910e2d4c41c88450ee2250c848886c8277035c5f686f506dd04e65078b5307d620e419a8a9915aa295c2ff88450c6600446f586311e621e5c21082cf058a04e410740479602043c5a980d1008e22440bd40478d8a0cd45ba8b650ada2e8454c8ad514ae2eb441c83eb120e207446e89a1137e37d44ad89d1132e011c5d3861b176a1dcc8ce8edf23c618cc59f8be91d7e314c20d8107072e094448d8163178d011e5b28b750ada26844cb88dd13a2241c477893313122264687856715ee035c0868bed06de2c442478633041a1b4c573832d0d3e03f415181cd008e04ea0eec5f703ba1a72797c78511061eec768c56710092c060878b651742034458086a50d4e2e645c5878d22e61bb25c5cb8f165f18a45d64b01821e2d945808b528777158c1dd4b01971e2dd42b68ba115aa295c3148bad171626fc76887db165e273478c8fe5176a2e646da8b009e332ebc8918f0b8f523cea6dacedf1ee92cbe52e8b2e960315b454c8ad5132e28345808c531b6a2f1a76fc777043630d26dacbfd0f5a2ebc3848db504a22cfa768cb8f0c522eb43ce8ba684231c8c1084ec790a24392752d06123a93a1641d8f1885d30ccc174469388121a4a737c3511fdd21fe3e5887f10d2196c35d866510d60724565871d17760c1c3b78fe30a42234a1f9c3ab07e508466ee82109bd720f46f54e439bba390a062c851018933d62578cf485d71c841754e35837e43aa034c01900d11a4e0378e8480bb0d6402e424d8d5e0932348c6930d2137c632e91dc9bb310d48df43cf885a0f3a6dfc72323592a4e0e48a929b3312ec83b4d91803e405255fc335157d35264118d9893ab17b44ea4d3f8b0246ca69dc7d31b2134de1939190982b163c60a4d17866a445a48dc839123533de2c38ede99931afc6a44caf8b023f7a49fc6b3127d329635c8fec983f1b0c66447c9910a1f22600c34920a927fe44889fe94a311e45284b8b866a241c41e8b2f9d9e2eba580ca0d132e190c73b8f97175e04246da8b3e95cf314c56a8a9914ae0834109821904362c445f488c1065a227478f84ad15ee1c2c38385bf02023d8a126c7ad049a1c224ecc78513b12b9605788a894831ad43c68d330ddd043e7f8810e8a9b39bc5ac43998e0608c4173c2a3053e0c8413a410f85ce34bc08742e781a2379c068810f05ce1c0c658854d07322e8c5c88b771762431c41390e710ae283c6728abb01f22b945a0882b068a290464a4ae596ce15b4567cd530f062be21ccd17d021e0b9c03680d1021e0b9c658854d0dfe0e6454dc78307a11bfe65886ff16d129062ef89db889e272e1188d408dff2d6403686fe8f8f15e469f470384563b1a1e8c56d1d3e) (ReplayFast.packedGroup 6 0x26445cd8bb1218e2ea45a088270e4206a449e80a316260f6c1258417202106a62b686e315f22f5c6a9841719ca2172082c34707ea0dec2158c9510e6311c88f404980663fc40d483171fe20d5c0998629062e04cc1ab8033076e2e8c5958b9b14b62ec48638ad9153a2ea4413852b04ca0fcc57c8049127a2c4a024c105009235721f9c3330ada354c4cb88cf07e514ae5d8842b198e289407c823f1576378445743178c6a0c5c28fc8811e850c5e18b8033068e0fd41bd8991046608ac88e83f5068e147c8d78eab085e10b4573846d8a1243bc30a43178c6a447401983170353220421888ef13b606a44a18f7700320054236431780661a2488e831716c228ec55c812b16ba2c6c5b18b6716062da4598875f0f520ea43928835066635145158a0f084a108c6b78d6b015220c485d870c862f44748bf80330a3e40cc18b91af06aa208c62386b513d220444f6431794263cb4019842d085e105c18b88c30ada1a244f48ec71642291c5448ac5166e2c2445c8a0f06660ea42958dbc8a3f147c5214a2b9ae63b1a4f4c62914250c5e01986b51456208c1a98355062e20444f44317806628ac1aa83531046230c50986b50c5228d44f686390a160c5c30b817718bd28ae5098f2d006628ac4618a130c522b3a515c6b5057a089428f8a2b19e12b3e0198a350c72290c81991af085e10b445c850921e1290e35a878f0a06290c8779180946b2e343d480330d122cdc2b68857141e33946a9878315dd230e4618a128a3f1e3c28f48c38c52230a515cc5f20663f82509c56d223a00cc3448bb1218e209c5a08a1310ae283c6728ace942744745c880330d122d044138ba9153a2b648638bb114b62cac35a80491626284c411835306aa27bc408c50b062e28ac62f43178a16463c6d74049902215b41d4824b0e4a358c3848de3020604244e989d1095e22dc508862b0c4e3c3470c8049062e2302509d11d00661d1c5098c5f07f205dc1f082bd0eba402430a4a138d6a1bbc112822f2012290c8198075235e3abc0bb842f1eee142451a86168d131ad4215834d10e604f4663839f00821a245098b2f87f2317a4a1c8ef002e42d44a1413382662d82580cc230f492abe2c7850b1b2d1e663cc8e4a95371ad41a3822b2061290e35a878f0a06365a0c8c6f303221bba520c8ef0352250c8324a25869a0e7a45dcbed01fa2892146c4ad1e7d012645d88c1009208541464a258c4e3be24fac73f00d9276e338844510d9041639086410d4e15b46f184ad095e37fc6728d6b1dbe290c6da862b182636fc41888c5178e041445249d9807a00e401d8c3c92b711144a148ef91de0d540bf8a24928705f46d680910ce2468447bc50b0f5523be3e982bb1a761b04285876e90fb216c42b84170f4e3312439c6c11e811fde8de8b6e84cb1fdc5a0413391b62da204cc839107a2ec2019c04700662d945d08b29171e026435286a7173204cc5974099806609945d78b53008e2ca48918099171e21cc5208b2f16c921ce41e8b7516ca15b45d08b990e362cfc1a28f25175a1e742058ba7176a0de43d4820d0ef7215c5078dff1a7a30d238dc83d06763c52132c033008e099459446ff85822c421e8c86d10e621a2160c2310e921bc4381901b09324482132cb6510522e2a0bdcecf22b504ce3c68d3314821b94379406d8d6a04ca019cff122fe011c4a180331fe2205c3528811021e18e4353806d155e09945bb8b9117622e6c0bd8ea9104e215c3a28a0f0e0622cc6728e3b20962aec33f80f9039206f464a845d16820b7c6a982c115f109960238033128601b437a826500da3fc41e8917d11ee18a454d8b9287a343348f0417b8f0a276439f86ed0cfe128c0e4904b1c8d01b63538ff1021e19bc338888102f621f46588745216d00ce4fa89431fe200cc37a86ff168e2d145aa895b16ae2d3403683d08dff3fc401986f5021e18e43bd826517222ec45d48827107a215c5078ce51ad62aec07c8c951886105c11f8f850e122e6c392871b13b62c4a132c06d04ca3fc4314835684cb3fc45b488db04ca1bfa3bdcff100661bd408786390ef62ddc5b38b9114b62b645d88ba9104e2d042b6883d10ae33d45078ce51ad62aec6a985bb0212041c57c84ad179a0b04384872516251dee7f8917d0066043c37a8ff10c7223bc47b8a9b0ada20e43c1877a91ef1d1437f48ef90720d5c8f091d711b62ce42b6833b1e2624523bdcb4307722bea019cff1021e18e43378671110223bc01988811bf61dec47b856d187220e45808b370772304261cc88110f900ce44084371eda00cc8b84b01910218a443e494396423fc458d862916551c6e132882a892743b475343b9867644e46a940478bfe011c31c83b916ca2dd452b8ad517422d4c2b6871b0cba196432d910d175e026441e84930d4e2e644ff8bad12862e9c3d4884b04fe215c59f8ec5141e03e461c494391320c943c287bf100d124e32d8baf01322dd45d0865b175e197432c910d0ada18e42498f0b174d124e19284928e370ee45d08b65008e1c6c35286a71732250c5c5878d0f3a28d48a3918092872e645c78fe5165d1c6e1dc8b8f16a62d945ba856d17421c6c5c5879d1e322e9a38dcecf165d18de64c827e877333441dc44938f7e39421dcc04707723fc48bf8ff122ca45f44088b010d4e1c6c1ac81370c6e3aa455786af0d5a))) (q (ReplayFast.packedGroup 6 0x7a44ad86e9974e2e645d687730dd107a617782b10bce125c4f581e9002d26ee2f382288ea7125c2c18e630d761f2c5ec90e316de133c6d845e785de0ac424484a5092e179c7678d5d0ce219bc70d87d3011a45343b886e9974e2ca45a98b99175a2e845e28e068bcf19c433786bb0f9636c45dd8a8b099e347a223c0e706960e2216cc2d912b60052158c2b10b06320c3078503088e3b645228865191d060604888ef0301111e2f382b19ac219ac2c18aa3088e46cc83f8ed9128e450c28585031f7634ec03a89bb0ce219bc177875305622b1c00b8b391a6d0ac604682b10d860d243744b0180e201bc54187a50a16457a223c2ef088e386a52ac7492075111e3e98d610b06251c8a1850b019a16942f882ef1d9e19c433784470d6a209405f808d229a25243b88c38888f1f4c3358aa31ac2160c4a391431a763eec28580cd0b4a17c41778ecf0ce219bc3a98a55017e02ec2238ba716522d4c5cc8bad167e2bdc1d58773157d111e223908c94ab160c2d285f1128e346c52a8b0101192a8e35d87cb177635845514c3996522d4c5d68b3f18722bda580c06f16024532551c7cb0d76160c2d2894717fe450c05f850b011a080c5514d6185de35764778e1a8de31cbc35986f08bcf160c8e885e69a9b08ac7504d23888e41847ee4d1f9a3e348a69dc47f1d6534ce25c84868ea71d4c02784ec9a3f1af435f808c94ab160c2d28a55128d343e39e829c9a0710e43e9886e99e3320c30786110a0605c4617914885b31f442848c2d05b1179e2c185e6999f1e548c941e98fa607a209cc6ad027122fe2f688be86530ca411682a2845321ec1144ca781da0e02646c32905460b8c4044c7588c2459c232487990f208a2636c52110992eee3378671177531560ed845c98a709847914c4d84c21c5a61cc3ab157d0b662c1866f0fa2142416c86170d823c0a59cc015003200fa592c5f30b063b92108c6a710720ee42bc833b0272040c12583ad072a18bc4a0862d13820842206ca01181e33942068ed6801f003c7934af18e8a3152557c4371afd290e3e78e4893cf098c83d49a5955e11fc57347d7a0b629ca222c7cf0edd110e523810f088619c42228e628887291c39c810f088619bc52387d7134a23bc00a47d78d7e0d4c00b90b50fae2bc24d2c10f088619bc52388ef003221fe35d8b568fab12e47494443821e291c221887f0faa2c94523872d0d7621fc523810f088626943e58bba934b291c877808f1f522ce243fca47021e110c2c8817f1899110e2218fe68fab1f5400b89a5148d1f560878a470d762d5c3ea8b6f1fce00623eac7d509861c4a2e2c87f148d043e52386bb021e17140be81c91b5a279c08785c5039205f46d68a4301160d5489985030515290e285828b0b8b043c52385c50b1e16442c48a43194e269433f4b25934a005a2e2ca47021e290c39c8c2315ce19fc26285c5225d290e52387390cb22dbc5738b250cb2290a611c5470a961c4a60ac73916dd290e60a87cf05761dbc521850b0089305632e8405002a2d5a184c30506121c521b0cdff0db60d844934c1191261ccc6f24beb856a1e2c3b44bcf89961a6a5e6c7111011043e52386bb179a291c08789a58a121f3461645418a8a1504664410f821e2f3487789a5104a36140474bcd948e1aec0878a47085e2dbc5c5c739148d2dc62c7859116ad2dbe5738acb184e1c524d2c59113492d5e02180450e312d1e25e895c9673130c5e74b23911632a2087ca4716462ce40874b238d76291a087cb471816291c0878b250b1e291c86f80451516443c5914b479816291c641904707ee311c02180451516023488787189673302c3e68c83198a023a592ccc50f9e005a591d0851b612bce25c8d9095e31c541338201232e4092573c7191d821c4a567c7cd18892ade25c849914412abe2a285410e25292e37183e091ef23dc57c4a4799a200ca521c35518d9290641a885b07630ec467f4a3585c608ea515c6b5056a317c3b647f78fee2dc24ccc333156d23de5798af5032a2bc2378c6f105c61bb215fcb4304ca2cea087c10f02fa302c6d6808a821f024404988f680d322244cc403380661624024866b021e178c89485cd097601a4477847480d3024c4ad404980660124087866d0cd218e47f885e31c4234bc0998357190a01a4417871f0c522e8c5d88b1316822e6c4138a77057d284e5928b2d16563f3459149ed81ae0dba034c069086639944ac8f9910e61b042858aaf019227a6038806f0f49276e1828993861a1dba102ca4b151a2b245f54127808a01042e94049806638840198ff1040a276c4c9866d0bc601241db85890ebe340c0938873182a1e0c1a3848902660d5c31490c893b7178c2c485cb096e1d7c60586e0932719b43348d1f085a0052102cc8500650126215834d0066289473285891bda0814439804892870c8c461c25f054121768cd83e09023049423a41279912049c4c9475f86a63f4a344c4f109de148c2b4452b89de11f479c43cf85c208f218bc11d18e901260208043074500ce0198049062e10c452043178dea012418b8b6f16f22dc47f891bc862f012488e917c835335cc42c40498dea0122082c8951c4d0126019804913220fd40828881086232c41e7845f0532415a082c04900663fc48bf8105062e3fc409983570c5201247f88317026600cc1a383f506f6) (q (ReplayFast.packedGroup 6 0x42cc77a4281825e30a48598b38845315bc2b68b6a825f088c1a4812788160de2032c113018601340938093023604640ed839900ca04bc00f8f60825f030c09381db1cc203a408d8113023201340498477037e071488f822905ce13bc1ba822d06ee298c23f80750a4a0f7436f41278226030c026812f1cc22a2c5808c9b024e11d425d8ee3096a1524522801b06960454686827505420cb422d845110de186a093c0c31516044c02683211e3e0a84111825f145a045c25b85c70b92049a097c1130186013407680df01d20514140911f045213bc25a84b708ea04bc19088c28503007c1118703193e005c52284bb1e7108a688f8495209601d4193839c8227030c026873d213a2fdc0898475097a2a2c27884ef01da037c88f853f093214ac67c8cc3025d044e39e804d213a030c08981c503b6022c73084b901d213c427785230293412c8d18074818701342fd85f70be20a0439e909d0186024c5ec840b17c2412a061c04d05021cf45fb8229029205342f285f10bee17ec23a84bd0186412c2548381051e1c6441083888953412c39e8bf708ea12f42258d27025e00741a58d0d0952119c276855d1135030e140873d009a030c5e24bf784c20c841504be18226022c82e84b92142163c59c4bd982920a0439e804d213a05341c08aa308ea044c0e2808b20ba117425c828f0e312f1625e8bbb8ab213b2061c1490502112c39e804d213a17c42fb85fb092a01041a580c70186343461486151671112e5dd90a884530a0439e814904520e0478f844b08ae35525ddc4a31b852ce61538bac84530a0439e804d213a08a4190828f167108a639e82a104c208a421d81c71cc508a682982289673409c23a81130116417471b4281850217ec2fb81490bca05340268b0116722f1443d8bbb070208340bd80f9175a2e9c5c18ba117322dd45c78cdd1e5607525e2c461087610dc0978bc386960dea5ddc885190d2ce6140817b0be217ec2058b65170618845d64281809a052458085fb16720a041c0840b0c352c068f3874907310a062fd814916722eec11882810c3643cc5804bbb9042425c68682310c352ce60a68149009a0cb43a78ecb1e3e07e41ce904b08120a042b18d5f008226ec617902b10110a061118231029217ec59c8041050212545dd861a8503088c59c80410bca0524026840b1a1a43cc411812f038a315414c828121412eee026874f0ac60a042764b39846205242fd804d06960454686861b0e9e158c1408223046213b424a852700820d2c686861b065a2024150830d04e92c161538f7096031794856822d0292053482581a300e90e7655182a108ba0e7413a4aa3812a024419082a115961172545c04d1cc213c427781e10a460dce825909500e90a060268281022e12ec25b811b008232f423a4281809a0a041508f1f03f20dcc5168e29022a097c23a84b5148928b613a8095012228b21b9c34b068a09d4048812e85030cb4190837308ae116c80c8b0515160d2c1a3804508fe12d43ec828086e701344158a8b06960d141a482e7025e0dcc0e281db08c12a2e1968d0d2036186a3fbc7f716f12916020812f0446096c14f4a2d8992007409749bb8226218e0ed84e090c317ac45348038d661cbc376465b9436291a19fc81b067e0cf42df860b17dd080e1018823104238c438a87cf0eae0a2c00b45c596a62afc59443d190c2218c0e542d585aa200a0c0c6b30e622b9a0bdc18102f617144dd817b0cb60f423c5c78b19fa201a4f1c2330ddd26ee443817a92fb1cc44be4441888221b24c2c22b0321256e3599098871f076c232417b830205ec1c78e03148d1ca63948b44928f26142df48ef8d661cac3894879823635ea374c97917ed106619d8e5f051a1f1c374889d04a2106408383968ea71eb43a94865840209b23e9cf1f03f209d23e4c16b078d1d4e1288f788e3b098c79146e99c32227408382168ce3376c5b8466f974e19ae7488b108a6b007425b85348c872f8411780748c17190c6a741ff83fe08ea2f3cfbb2125136e6218ffa871f05ec0c08a47071e3e82237c0391c21111e35d873b14850e3e0c08a470d7619c43378c1482f706040bd431f88be1194819904b05ca067c20a42d98e7a3132114c6bb1889060616c822905de06043dd858317b233c488642d984521f240c0422985de06041148e1b030222148dd87bb0b060c9421c82d9101a28b44a384db0b510b666178075063e201a158c5f108dd08a639a8dba83d301344a1418183d2196c15585e9030202f453d418183d2196c1558a2f10f2160c5ec8c8303020bbc8a581e90cb617a415581b7110e1a720c0c0910fa6060404686c3160107a615884a103d2111c15881e905b208a424b875305de160c432910c8453125c25082290ea612942c1809111de1f4c046914d06921e94171838f0c210b660f482b1094212942c1866b0cde19c416c801b0696039c00a87d31a4633dc75a80cb0c1605d403a8ee905ca0b8c6c642d985de386c158849703d2160c5e141e992b60bbc1588489094a179c38e81e90dd223bc16c471d8b06398c35d87cb17b2438c38e495b8bce08a238ecacb16de133c38e45e78cde07a4338801511de0ac4252848905de3b3c374866f0ce200543e985830d762ffc05f85a9099a137c38941e98bce07a43a9c58313c507a617782b1094a179c3a984891376) (ReplayFast.packedGroup 6 0x7140d0815081871ffc401406581ba26ea02bc07100e6158c11d84a30f362f342764043809a019419480570e7a2fdc84e811300ea030c19690a31e3e04bc56381db02a2037c02184b921d104be2b18bc50f86149c40440c3818617c4194811300ea019402b804d0e7a2fdc2fb812f0696037c4dd80150896138425e8bc50bce149c0a482a1029e0fd4526876b009a015c39e8bf7025e037c4dd87cd0029053e09780df1785052622a837a825f0ca4089807500ae013439e909d018617ec0a4812f097227aa0a4c49513d504be194811300ea015c026873d213a2fdc06185fb00ca27ac1df88630186053c194811300ea013402b873d09da14942f885f71b86179c8e68bf70bf61af41df8719025e0ddc147845d08ce10ec44d412f8226015c026873d213a2644800411380ae1cf424140578652030c2f285f70bf6019402683990816015c08984df09ae06141b98075029e08b469b812f029235044f241858816061468690190696212463682e6830b102c06f814f025e21240c2832108ba0c3c18386c10e01061606f812f1092053c1ce840b050209d414984a90cee08244c883790536061441088230396114c78742098952024c3ec8073053211742178a610a020822149c0df025e2124205801909f20b9c149837885cf208441184868527102c1ba91ca850335041498c4282270e64194804d02260c9c19080750502037c097884908ee12546af84ed09020b9c41244a990f610ec23042e7868a0dd41734281881601940268d0d09c240641a581db077e2122089c39906520134150828121e634340c0882102250a061948f1f045a01d4111804d05420e6420580c301be053c8748aa305020efa23bc40b0a4a213222dc0df1091015e205832d00ad0efe24a8019096a2eea1ccc0c30be217dc2fd915a85030a3c14082748653019407481e109c10a0621a8c54830301343e982a0808701341948075009a0cb42b18ecb09da125402140c380ca01340ab8a17095227f407680df03b60a0406183bf0732116c0c084cf02f601241ce84768303116c061806513fa076c026815701da1cf40c08bf700323ce2267c4cf08ef11dc27786890a460ca403a445b80ca01340ab80df050227f40ed80c3077e03b450b8045090211fc307845b099f1d4477a445b80ca27f4026815701be12a414080c303b60efc1cc8045097211fc00c8ec5064211dc17382a1045a3b0418280750a4a1daa1ccc5d1096e1b82061c4cf01860134032815701be03b42548a1708b605ec024839d0732134c19380750ab213cc251861a89a7133c032804d142e055c076817b00920e7406f84a905423c7c0fc8043046208b487784b50a56428403a44cf8952013439e84bd09e2156403a8483845a0c9c78f445b99360194026815701da285c77a4451868a406a1ccc04d065a15741508f1f09e207e425a804285030194026815701da285c1408ee30e7a116a140c06513fa076c026815701be285c0a283bf230e013403289fd03b60efc50b814505020e621dfc2232116005a1ccc04d00ca055c06f80ed18e6010c4918ad307321d444f5439987323ce2140c1450b16173a0a2c67902f619fa061c0c300ca01340ab80df025e2124241848115be0134032815701be04bc42489fd03b612d400c8321090611fc4ed829a81870134032815701be12a409788490816285c0618075045a34dc1bc8821064e444478f873d04ea044e18683050e01030e24a84ef09d61d3c2ac813b10990196061806505020efc20581131a9234341bc81450532114422e41138186044c0328751073a0a0425483bf022e04bc02084b71052102c08d811d009a133c23a867d064222442d344cf812a14f413a84eb1a6e125403a43bf877e1146140811b022e044c0328751073a030c2548183023a013426784d30a6a0c84185829b1a6e088c03a8041092a140425b8451090d14d623a844909760fd41a383e1056a0af403a8041092a270a269c11b023a045c2c580410446422c4c88448899f10e423a84bb0ce6133c6038d490b16113c81c8040899f19cc2e544a981d211f60f08e6088a30a042c584b70236047408980650ea20e74061804d104211f429a84eb0a7a11d456584391a6e19f42b0909e877f0a0408d8117018601341df8451096e162c27584a90a3a1b0424344a9818612a473081e106e512a60748145029111468bb80410446422c23a84bb09d6156486943bf8502046c08e81170226030c02683bf028a0784228847506e6125402082232115114604a8451003e125413a8d3700e911468bb9020877f0a0403287490ea2044c08d874f0186013473080e90292125488f8223211611d4831861a85030a0408c83bf01d2051422884a90ab6158423a8433029112a602680c300ca0a041df80e9028a12a422887510e9e1d24089861b0d4210dc3328ea48953102c0978d41223e08b414c807508ba125483884b513851146228811300ca116e3a8839d1de90efe228811300ca1d441ce80c3077e3982140c28108a303b481191b28503044c0328751073a030c02682811dee0efe0f28ef4873b05ec1df428180ca1d4408980c3009a024c0ed8e6101d20a0426784d3099211fc0e28149038e1a6c859852914c22ce2140c1c502921d443a78281223e1254275856107390a060e28149038e1d443a4874f19660a04275839d9f76)))) (q (q (ReplayFast.packedGroup 6 0x24ec41989638bde082249dd00707ca105c88988451759241640f858d8ed215143b645218ed21dbc290850c887b16342c5808a805f10f401748d598de3a523bbcbd5209908763908edf0eee0872469c7a914b1232e3e883a6918717ac82f85a91f8222ee072808a9173320c605808a858f0b1c5d1487f8d661e7c377852707fd21be88c81e690c70af48d34849966e369c5a547fb9132387a3c9c6ad1eb117f621d8439074d148e2c385850116207c274c4a514a9137625c847b892e13a222dc6bd098a172c32f84498b9e148c2e5410f8d663564743810e87130e9c1369042846f0b8c11b429b98462b9a087c29b0bf903ce4118cee81931cec06487fb021e03cc145c6bb0a42234c43740f3808603243fd86bb011a0a2c29380f310460d2c699808a81e701c435d837b01e603046e4428b808603243fd8447011e02341c4828b06f2235417187a485170d2c04580f300de1e9424c8dc2821f1cec4158881088e1aec046810f16e23724412808b08f6142c14540c98e76010c35d808f011a102482583f50a42112406488250b2213745b844498e760e064158299912e082214bc1c71ded061e21783da82a31f343e783a681d310bc1d3408f8816023c22d879314c21e540f080e9213e0e0480c90f3068e0d2c045884910f6068c0a8845d1fe6070422481870a1611120a8c32105320a5c23d81bf02a12126233846106420a6414b8e4d08f51d665d78b75006a2e0a22dc8210d7a1afc22d8d0c811f39a439e808e8bfb208c1a490f8851f16442c7808a83af2cd430c8b36811f023c20586bb14c2075c071828f06f22094111858b14510a3e0eb8891164602344118375239e3bd20ebc6bb14862984205838106f640641a3834b1452421c23d871903ae0a3c424408f90f62c8c20586bb14c2290c047837b203243cc1a3834b145211ec0eb81a302e221fa047cb2310f6023c4118347068a0dd48e7887e88f71aec1d389a519bd023e53080e30d761e4c448808d164617f4447840b06f220941118a2908f6120438987190f9a0a442b484f2811b023c149852710c6023412e82230d7e082c3ac873d0e29218e07385870b590236431808b81160232431c08f0b0a1af441242939db6412c149408f8e7a218a046c08f011a0e9a43fcbaf15ee2e0c59f8b5316ea192c2ba8e6b1b4d218e43183491046039c35d8b57092e12e4699886f8eae1c4a431c6bb0e7a21bc5218863203a0e22437c8230b0e16141be822316ad0e2679a90a907121e943dc8e2290c7018c686901910460d2c76189049093068c0e0845c8a3b1ee435d8789101214743b347ff8f12159440247f9a06610bc23147e183ca17dc4fe47d984c61cdc3e947c58f8a1f0c1d347d78ace1a7a3e9c6bb18911dd62308465119a459a39fcb7d0e4e2c1a388c2d3065d1c263f0900289b717dc02684da8e030e34627864c8ceb29343b744cf8e3a133c1318bb9184e07141d184c5211d19ce33a8673074d0bee42b82fb10b51b863a4898a8cff149c2d2467986f6028c5254401911610022f3cee30d1114ce68087b30a661c322d3cc95026d136e2b3874f09e111d6196874f1ca10e9e00c910c807f232c49d40198032005464888b8806b19343258f44803300542fa88b8802b006400b8015006a05ec341803f13de011643a8cd4807f006400b8015199500d600b801500321bd40109075007e31743d48015002e006437a803f18ba008401a872109b6347201fc73910fd00d62d3906520ea190434181450dee0e9c42b8a0f1bfe00fc6b58034807f169c83286f5002e006400a8045007e205c2b6857513e626ac2f786890e8a26f46bc8f26874f006400b8015106a20ec41e89ef135626e45238583199e411a01ac5a720ca0a343208017002a00644d1896308ea2b1c42b8cf5141e28344c68ce50b7a00d43848bf913e2310c7fd8a5d134226e4198842b074d136e34186f5002e006400a8045007e1d1434485ef13e6291c30c8f1a806b1a0c2d390650dea005c00c8015008a00fc4b1803508ea2b1c35386af1a3a1d1434485fb0bde36244f98d531176136c4f845a78bc6169a2e3c6391b4d169e6fd8019002a005c6448589008a11d42e88c910cf915262f78df68a631cfc298453f8ac23a6229ac5dd097e1742295cb690c522ec2291c5c9038e2b9a277c3451eda325413480ba89db16045ff429b868a0d2469490870535135e3598da91e6d134e02784f2899f2ee426282630e621acc718871d1cde2d5c1a78e39194a204225ac5f5193112a62c2849f0b591256560817b15b9120e320863b168605ec59a447791d233a2229c5eb14f5112e5d8863d17090efe76a8bb087330d1435d89e6817729cc05d87d6871f283c6b7900286e72db42b68b5c86cf313c1b343299f6605ec114c32904522d62194c2291ca50c1e3998974858f401c5d8882710ad0a6e0e385ca85271fe403a42818eea3da213cc23300e908ee1318922845b0864393877311d1087661a87e51f360b1c13c821c84130a9c5c28b910c322d9a0c2c5fb1901053e35d81498e76279a097ca4d1325044e0e3814481bf1acc67c8bb9086a309a061c4b9093213b2032c0750f42392a02bc04d17ee0cb48518f1f158e076c02b82e123464714235871109a2323202bc04d00860cb48518f1f04ba015c0ed80750476019487484b9093213b4061838f08ce) (q (ReplayFast.packedGroup 6 0x8607280150d6a1cb47a88703004104f62958b9281cb2a2c00a801714f6317c3c78b8f0c522d940b6907f01de1bac8374021956e022a00ac0210fba0052010c17b14f61e148708791002a160c010878f0f1a385407282031ab1039653d801502da160c62f808b01ca34c208fc13d2016022a00ac78d002e456c3c6817b14f6005c00a813722c900563c6817b002e008450d86b50f2229ec39682c10ee2057c1b38447002a2adc26585e3023e02645d890c714ee216c6b8912c823f14ac314917d0c82047a265c2631bb10d9e5a58b21172246345778b5d14160fac06b8a01157e24dc1d783ab13da32e45848b37041a2ee426c868682bf00843c28a7b02be22d40bd90e0858314243e686751c61057e010878d02be0b0449e8bac858305ec160893d175d0b063b8878d14f6005c50a89fb18c61e3c3c88e1504ee1bdc35a893d16a62adc1608da7167e2b5c5218dd914cd0b060bd86392246162443c82b99486299a0afc93d165100860bd878d0f0a005c53d80990ee21ad40af8ba917562e9c5a88b270092282c000858302da27ec3a3887118c643047588949027a00820afc15f0f1a005c523915a82bf05ec3c68785002e29ec04c8c5f0ee21f7444d8bad175e2d4c5d08b290f52282c4fd8c6310ae216431c84170556065c3ba4017945e005a097c16d0b061ad4743867b0115005e0af8785002e2e9a023c0f913f9005e097815f02f6005c1ce878d0d0629ec04c8c5f03121e3c3b886b5175a2a645d78a5715aa2d4c5b28ba116ea011c3d48b2920960d9c1608b11080a0ae442b8a0d1422303c6e689790fc615b467a863114a510165fe831512690d9e39286fe85732b5452b817b175e18e432986511906386437489fb18c62f4c59f834504cd04be62f8589139e195c09786110a1605d60ba808a84cf1c0c0ecc0e306f5026604c8e9f16a904be53d8c5f0b12195c3088197025e162432b861103b222342f085cb0d36135471a41d98bba1732097c6b5069e37ba00bc12f002e14243ab8267002e1d5c0978c5f0d6a076432e893f03f21cbc3cf87130996133434d4017825e1e4453d86b50572005c3b78a4d127d005e09787cd1be2005a15cc2b90889099e1338016825f28bc097416d8b06142c24f816c825f1e140bd815f0f2229ec35a85910116163c641850b080a18e432b812f0f9e18241b38d5b0e3a4382304ca210dca1c5a1b3ca7b02f612ac5d78b5316ca2dd459f83671b4d16462c8916318be05d40af86150eae1e1453d86b502ea1644308865d0c11047e5a28b1b16d2047c1f58a408c130e9c0bd8591104a314c8b7415f8f22057c00d85911186114e52383ff912e025a0afc7910d6a057c045858f1906142c20288c3148e1cb4184844482bf1e3c229815f069208ac1ff44538f2229ec62f878f0d6a3aac0b88453148e1cb410188250c1a27543e690451c61057e62f86b502be160c523872d0c12184c28487571ba63cdc13385f503f2005c3cf81d9179d182632e86590c12275600c90350889057e3c88c5f0c2a458c0af8757074e099c52389d5158e114a133c267127d2b1e36380f494f739fc2218c5f02ee29ea545c78d175929ee2c186150a1629d64d6835586a60d52197c1e5065d299e56783a694c7205c2cb86d4946f16c4341863b146e4302180c30120ad28de0bd8b808a6703b487b4115946e283a044c8b50bf6298c5c0817b148e160c5328b2501122cf40188ce1190243641a68ded022a3482044ca63170222d45238a65172e2c945938b9f0b0617ec044853305130ccc35383a90e463d7a044ca63170222d45238b25164e0ccc0bd808905122eac41e900516a2298461f4289916a298c5c08a4714ca2e5c0bd8bab173e04c45688a95051214ce49e8b0e851328344e68941122e092c1d48723051236fc29981b314e90a2612583a90e460a22531c5fb19022ea458c861d1719045600d81150bbd297619982191f61045e08b905c94ab07245b74a4b8bde01aa241cb3709062cca522c5f314351b363668cc2947b20841a5c349069528b62628e9292470c2c13941499046207c0a448f791ee2bea479c25d12450d2e1a2834b210e373a0a0c8f3028128a61d0839f1d36006c1374a17960e15bc58149f396f215d45c3411f94ce2da2065c0cb0115010608f80408d9b178c39c84bf0d9a152c22449f1910228f23ccc7410f3110e621c8464865f17dc34d42d3869a117419782d307b50cbe1a6832f05fa0f6a4f7c5f703ca38324f5c3252149279e3338d1093b707942fb86a2928f0d244a349c3875a092c0d4491d911224724decb1d1df619040bd8b2c9377040c1d68dc11aa5179e6b68d748ba3179c34485cb0ba2024c80b495b898a256a4dcc3490696022a071c0e30115199e33286669357164c88049a58dc60dea4d1c88b1c7d251e1a3834b200211e404545318d6a14c24a1c46108ce0c041974485803e121480046678cce0e9a1aac355011524a64a389288647098c39b8e3d209a0714164906d0d7e098c39b871720520e9c19189431a1e135451a8808932717ac620493b94a215143b448338f7a1efc1d347f5887a35623f7c6a70d5609523c3c3a90f0d122e450848b17d11e1e1998d871a0e305a009c7bb0f0e1d5c3df87bd074e004c3f747f186762bac77547ef83761fd43f88466802706ec0e487f10fde1e9c3b890db0026) (ReplayFast.packedGroup 6 0xcfe0ea8a4719a23d2c5c9421186aa20920eac73919a207540c289c7027907566688b9303aa3dec2a4852a83ab2bec39c8c6b17562c540528b2d075e2e745d88a9f0f0229bc5b484430c422e1a052ccd1014a355c537813c82530d1457989b8814b04a458a8cd1173a02942f18c811c422eac5d88773174a1a9c39183bf0696075443c89cc83ab162475186a70e163de425587a70b9e23542c84129814a178c6408bb1174a33445c98b1504962d0c5de8ed2814b2e745d28cd117262c545bc812908362eac7f88bb1042226540ea823f04962d0c5de8c43014a2e1a0eaccd117262e745d286a70252106c7f88bb11756084461b8b150e461c2c7bc87ad03aa2d0c5de83be83ab2e4c3538bb108362eac2068395132a2de456e8a5f03aa0e1419f440d9d3e39f45a343958c52241c5b48b2513e507565bc8b9315ba297c5508bdd150e12bc4ca86a703aa182c08388c717de258419e8907072220e421442118ee62e944df8e070c3a12245c38bb7148d075661b8bdd132a161c1ca412999a22e7458a8ba515f604a45a181d50bde2de45c98add15421524640882f17562ec43b98ed50b063a8c108863901a241241fa8991046e144a108cea30496040c1d68d63081a0844422878107ca372c1a3837b15ca1b0405e41d59726291c7a5412996f233445c9834502523db464a80f9177a2e1c0ea8ce5141e2f0c3e080ba97872e1c5c985ef0a92320430e82c6977b2ef45234129886a2f0c7f5812897870d141d185df0f8207e42f78d41089e20b2094c1290b212ef62c18ea6968f2d1c74f4bbb826e1e025dcc78f18be412c0ec434b8696291a5d9c28913992e2e07085a895170d1454580f28ff3077c3fc44e78382006a16eca7903ca119423090ab05ba01d40d086a309ce36525b8c897026d2dae3b4876d0a8a1432007c00f148d2d1e221900692bb225c71f4101820203f45e5494992ba2d1c25c8ae701ce09ac1cf83a112920e9a549c08b06f522e62ba83ab06663c82439c34d10e622e2413c827174522e62c18ded201622e40bf802f0c2a33641d38a931be52d9e1f5899895871cb4561434b8d7637bc5c5834a96af1ee43b44b5181c6032a572cae510ba184430a8543074d2b960be8c1c8953208c2d2437d89520df2003c0db000e2b925a7c8d31ada22ba5a6cda5088512a625489b8882710445a687a101de104c2d686eb093e273a5a6cb4f169a285437983771099285635c8a14969f10442d68b4d894e46d25a5c6bb225d2d260d083de968b0c3c89240f3904a29cc07980c120b23b2258bc63902d9054e0a98ae3075a2c5a59ec851026d2ce63c08851195510fe35d834d1bda00b407a8d0b057a150421f83a7215e38e2599c6bd024521e64e086d509123a52339c673195e21e41d3447b896e11ea383c6631d710be638582f90e0d2c9e0708156856312dc24b82b096471794026831703d2359421e81db1eb63b8c1d3480f91320cb42b3880e90d3199c4344b058b1e2c0e6b88914822f2c042e785cb0236045c14d4b01903e2ef421e4af58f8a2022575c6531ba12b9e2198435074d2b7e1a2918295b72264825846108be078c19580748307060c0df801a830745b40df8182959f175426385ca95972304140821b0db92b1e68087b317650b26164839e90db1f4c3c58a4c8da317f4339886c8b3b1b442ce45d18bc63c7425f88970ba2286c027411f8d76047a55bc23f0fa52a2e1a28269073e310c53dc1c50251294e751808a93cf17cc6ef47818f022d1453789e6846b07e411a47818b2a294c3418780829f0d440a74a6793722092529cb4b07fe279a510c6511999279e4f38a21168a291c5a486210c322d5462c8b4a944329944f34a158d6e022a4f3ca1505de279a1cac33f0729285650a854913cd28565a78b4d1fe22d524f3ca471692279c5aa86211689279e3a68b4b168a291c77847dd84261f7416649d581ce20924e7c9b906fd25e628090009297178c5354411882208ac07a494984d2010249ac73101be38f2461c33901a60db23eec813102e206c7b9448b9dfe1b5c36a821309151dd635e86bf223d06d60d781b521f51d4e5058d151d991bfe2eb8fda8dcb17b42d48f0901c11b1e2f08f5a843b03d4412405f80be0872343c595160919ee40c8c568ceb190456d451382f6144a304c0e7228916464dc91de8b1f0cec80740c9860e032218bc34f062d162e3908ede869310f48a7415f8692057a22dc58b08b5161e390875289b336bc1aa402f869a00ba26ac3451e9d0d4664980e681eb16141a840e7869e03d2045c0e7011505ce0b9808a82f305e404541238246022a06ec0dd01150386070808a82ff05fc04540bf817e022a060c0c101150d462c3808a817b02f404540f586a2022a063c0c7011502ae055808a803b007407a40f7803a03da0c1c01d0305006e00d81828253006c09444cb960e1884581444b98be241221dc8871f22279a1c0c0eb12950d9e00b878d025e067c180cd7d04110b1e22582c6833f04bc29186c6832f067c0cb8862858318845bf408981122bd2105cb87040718845b4412f825e1d142f784a50d8e1e0c2c0804f180505b64408a8f10d221b43e8843b0031057e115820a825f1e3400b8745070103962fd8afa80932ec45aa8b4116ee2c4c4dd8af88043119c1808460802f05ec53d8017002a0394010812f0091))) (q (ReplayFast.packedGroup 6 0xe9c0918ec48323303c41c83eb1416146c105853112aa0cd446f88e511f222ac1c582c51b562e741e384210c0605aa003c8cf066a0fac1b78c0f1072064c505851b004e039429889a1000e033c54c8b991c8223ea003c335119e0fac1b780e51732303c41c83eb0326282c28d80270a62255419a838b059a22ac46488ff11ca249400388a90c420642179c14f01ca2e9a0a7c3b706b2303c072820b0fb6282c3b8877305e62e640a790e085e7303c29880e514ae082c3ed8b650dd2247c47c88390c662ebc32d83eb14162554467833500ba0bcc1b7859901a606444d0841f07890bce0148c0f14161dcc41c83eb0a36259c2988955066a22ac46481ef11fe242c49289a1043e0bcc05b81ed22a1064660788390c66282c4aa83350b32034c4d0816b035a064220fc41f084212cc3e441919d9a246c0c884b28cb703946714203981e20e43128a0b0a3614c44aa83350406196a330cf9f1d990bce41c83eb066a0f1468b82f31f3d196e0f789a08c7f221c547863e8b3719844438d030b35132e44387cb0f59082e10584cb0c7f221c3d68c671195166e4438c0718ce0e9a265c20b110e2a3a229c45f21560c7a1ffca9914ae2f2a16ec8830f761eb2105c17b01ca3b9a101c6030afa07b468b414f8d6a1b82072c203029e303c50580e50f46082c7048e8b05b907be167906b03dd080e101820b81ca022410580e510821e8c10440e5829e02244678c0f07d605ec05284530996196c5b480e507fe2e72072c17b014a1f645a1899901c9132e0bd820288a705ec5238203829e02245ce8c0f04060ffe89e8baa8407292c052414f840605ec044814f108217bc052895d02790efe6118a54840702240a782030f4621044b1420390822e1c1df85eb04050e3e4358aaf0fa2044a16ec63f1719053e0448d091bf60292044c14f00620222160c35902a62bfc1d58ae0856f0eac1c78da6832301f40b5414f811233840004089919e303c1f5833506b20adc52382c1029e02243148b890d66282c3b88191041a0dbc3c18bf281130b04607913d05ba225460782c1227a0b7415b8a470d76022216ec84122f5022619a83eb119e0adc523814f181e44f404483b714161dc43dc82dc829f0b0415b8a4710a2303c1db8b5d14161dc40a7913d16c61aec3dc88950e660b764368768829f303c41c83eb14161dc4317862d1476291c29888cf066a0d641db8b5f0e5a1acc377820d1c1e0dbc645889516c6259c0e9911511560894472814f0156036c1d58b3081131ccc39d8089021a2c3a160c453056f0a9c1ff88cf07d60cd415b82c116b62df4153889716322bb40868e3f160d0b0615b8359076e18845af863510a2210488a895d04110ade15b82c116c10ade41c83eb066a065435389a104520adc5ad8b8105ba285c2f1806a85bb233c4e082190e46166c1b742b78ade2d8c44a856f04522554467883907d6210419a8359076e082430185e3078a01ac20b82b709960b7470783af15d117e635d8b568a6317e455c8ad5119e1d1c4018c3b041a041455482190a622b223a3cad50bf22ae46078ad110d22ac456885f915722b544678c0f14161dc43b98ac90d6a21fc61d820d0dde06443a38ac104fe187456e87a3158921fe1d483ab15522acc552486980622b1430e8a0b15821dc43b9858315921ad40e989d4900722544018add0062389c0004803814e041455283af15511eb654788688e071cdc77046cf8d6a06422fcc595119e18a43108ac515822b5452386cf01ae2a942fc8739114d1b3e2ca8a4700f601e403b805500a2014c1f5833506d60dbc3678aa50bf232e4102821915521cec53c46cf8b2a291c1d78b671552053c55841ef8d9e07ba366c4971bbe16aa343ce9d011517ee0a78a468ba3225c6544591805a0e9a064c0330d6603244be45878e560e72295c7370739144e39e84ef84c60d4483d44d7887a3ee2268c6b5002e0642266c6ab0682241a214c26b22ea0e821cac0e10b550cfe17081a100e90aae112822f00ea05d415540f399a203cc39c8a471fe20822079c1d91fe203cc52381330d0e0d5a079c82f0bf631dc0ec8ff1014a04a40798a0f1ade0cfc3e6839508523bb424184430f0245f43208b0915de0eb42c74429941e339435d82090886075441287c10ad61c6402484ab0b76316a1cacae709dd0cfe09486bb105e17ec7f887150f82075410440f382521aec41785fb1fe2103463b833f0f4e1c543e080f2867f0e5419f440da00e110c04c43958d76029477684430f022a2c5e98482867f215c05241d9825e0764523844308521e020ecc33f025f1ad43a28703072a04bc37786ed0466128c24c89472096076403a43958e8a1c0c0948cb9072a135c25c84cd1772200a1cac745025221fc1198de719720e54401894909a204ec3e68f36872b1d1438184a30932412c03a80e31c090cfe35a8745081a22d4289882b072a225c5dd8cc7067e008c3c78eb68a2722d435a87450ba210a43c089ab1ea6135c2668cb8885304dc5b88096881b1d14097833e872b1b3425f8d4708790cfe35a833e870b1ad400b898503a90d2e2b084a309e50cfe3778a1d0dda24ec3b640a5814a44740528cd114ca04f20eac28f104902960528ff1176102960528b2d067e17bc6fb8bab03aa2e9458a8b9d043233445c9877319ba187460d8b871406282c3c088732185) (q (ReplayFast.packedGroup 6 0x14402a8019149e027c56c8f7b15a21ea43928c0913ba318c4f08d6b1bfe09dc35388af1aea08fc55881ef155a09fc6c38ab50ee230fa0f7c4011eda2ad420b883d10b1074e04f874d15b1027e03b807900a601ec02880550032293c13b86f515a2027c55681ef0f462b740e980f283df2b4403b807900a601ec0288055149e2b1430e8ac1092a291c0e9c19514ca2b2204fc8410032027c2f785f50327291c104409f8dea2b4404f8d051591027e03b807900a601ec02880550032293c392809f014208643b98cdd11da1fb20b2c4970b4904be35980648033064456c827702ca00640c98ad5013e028465883071bce20bc56881b5136a37343f68773025e2b220dacac515ba382c32085e31579064e0b28ad51bce064456c830715a22b143938ac914ca0fa200cc19115b2027c03d807900ee015402880a100a6064c5688019040a1dcc39387ed03222b64556819315a2014c02a807700f201ec0288019040a086439381650d76027c04d89e113be24642988a97050e2ad41d4823f156238c45738a2480332b5400c819115b2059435d86ef002e2b04310861d1572218456241938032064c7c38ac88327074c0c98aad02ca1aec13b87d306120804136819115b205943e9823f036a245c2988ab5069a1aec2158e0115aa2d3444a8cc703db23340c141d38326006455681650d7601ec03c807700aa01440298f87040a074c184820683a70b5c0b286bb04ee1f4c1848a4d040209b40e98aab15b9074e0b2819115b20f943e9823f036a245c60786bb15aa2d345608cff0c421dc421f8ab883271ee4556819115b2059435d807b00f201dc02a805100a606b410281d3032607b455b81b483db245c2988ab507f22f6a0e9c05300aa01dc03c807b00a205940d6820503222b6423587d3185611fc11f8355036a2ad401489168327014c02a807700f201ec0288165035a08143dc8aad03222b6435d8193047e06d448b8531156a0f846158769185e05dc14541b58432027c04d8283075e2b5420d8aa4832705943e94019955a1aec13b807b00f201dc02a805100a628740c98205047208f41e781fd03f20b8c00c8b5715a100660c88ad902ca1aec04f80a10ee61c9c56a87151c621e9c3e787e70032277c0728187156906b63c285f8832709dc50e8aad02ca064c0d6806d15a106b65568277143a064c0c88ad902ca1aec04f80a115aa3d4c5618f8f03fa1dc438a8e310f4e1f2c3e7807d00321fa44ef8c0f01ca33fc55a83e5030d064e37585f915aa1aec13b81ad02f604d45f281930b0607620c9c211032506b635d87690eda1f34528419384fe2ad20c8c16518d62b520b5cbfb12bd059639c8ad482ab125c2d5414f950a2964540413d85da0c6209ac07d175d04c60ef87d6821b1ad44f140b793720a4a058c6bb1d190296673807480fb02946be807c815f243c3f7407d815e01f441740af8ea2029203ec5ef014a244409e402981ca082c0038bae801717a47064007829e002c00380290a6225546078a0b059e146c05780b11d9a07b44eb8c0f141620e428d8007059e00a429888c501ca2a6419a81ef040601f44d040b1800e00a46078a0b10720fac28d82cf0a62002c05788ab129e23940728131119e0cd420e80c503de0ecc1b589a10b3246e2057c0e5029e2e9c4aa883907d6210419a8359076e0624317818f171e0f1444c81e5082e31d203ec007181e282c167883907d6146c29880291192249445588ff12aa0cd445480b702d601f40d686608017053c0728ba7181e03940058a0b10720fac28d8007059e1dc4014820d041614c44aa833515ee3b9c5c785ff016218a43178b65119224940578b1103de0cb44d0810d167e0a7412d8fe91732084c0e988a901560b32086c0070052303c505883907d6146c1678531115623fc072895506b20edc6d180b702d602cc0da82b6815f0d6413b81368017001c072853110720fac19a800b15ee083410c8b99119e04341d7864f1ce602bc3118b830f0a1b3a057c2191732085454c86830052083451186f90f263e1c5d0400b81ca2bdc057884106b20edc588800b167e0eac09a400b9132002a09ac0e515ee233c1f5833506d6035c3278e7315321a0c00380290a62255441c8b3f1b46107476681ed058604d446286f912122294301821f0d52268209ac3eb066a03944678af706d6035c5b280cd0c462e0c2c1901281b71dc440740b18b0e14ac1138b98815f22642af80af01ca024c0038029029e14c46078a0b0ee2146c16780b1170618940b288330432202c1968b1081631dc4288839c815f157c44c8c0f14161dc43de8804804f17dc0aa400b865a2b9c229880e800f233c19a83eb06de009c0a78531181e282c28d8193000e1b140b288cf066a0fac1b78c0f1072064c5058e0f041603944aa82c51b560f1c0d680af001618844f6816b11fa25345d7841d0161002e072800b16c902c606283b280170bcc6078a0b0ee223d4003c8cf066a0fac1b78c0f1072064c505851b0ee20bcc06680271c1e082c072853112aa001c2cc80b10322036c1d58135075e2a645d78b9916ca2cfc588838b0fb223245d08925059a0f1468b88a91e62002c0f887b3083e17fc7738acd0eb1107e3d988c1102e1be42bf8aa7095e283c6b5870e859b22ac47f8b650ad6057430186f902d62e0c34181a503a6184466c8761028a) (ReplayFast.packedGroup 6 0x1f343b746cf9aa22982349ca3716e519ee35d8dec8cc703d453346618d7a34ca100c823040109e613c91108cb703bc50a91e900e9195640f903701e9193e11887491fd1192607581a28c77071c69446038be216ba2fcc5270dd644422fac7a71f0117462918d308b57088c4c8458787fa21722bfc82109723af22becb8f16ea448c31d817b1705150e63282d6839f2c440e78b3e8a6308ac4c842b3856601d2295c96d16c1146e6be861f01e50ffe167828a82032c340ca8b0a803300641ff400f801e0064080451980322b2a288c00f00321952245c019001e122a213c00f0032109a02fc01900bd0a0600c8280896b003c00c8d2a8833003c00c84188967006437443f380320fca237c01908dd12a600787c6892b00645f344818032212a235c019001e42c206cc019001e0362229c019001e3afa0b0c00f0032058221fc00f1c8105a6007801902d1107e007857c8837003c33d440180322fba1f4c00f1f790f3e0078f64878f003c77f43c3801e00643cb43b38032003c798439d80321be21cac00f1b6d0d2e0078a26801b003c0064309801e228217ec00f11490bce007889c85d3003c00c8bc685af003c00c88d0859f00640078e18859b003c00c88ac858b003c00c88c68107003c00c80828587006446440618032018215cc01911890a5600c8be8851700644604287875a2c345858195161d061e1fa818685070e8c53d839e84cf15d432589ba847745845a94207975e2d4c5d08b99167e1a9c38d42058ede150c29041b5907a3ac20c8cbb5174e2e845cc8b11175e2cfc3d4824b083a40420c6c73d0d760ae20aac1e50bca38320a7c1830b9d05064c085cc822b0bf438840e5881640b43db8692814317c405040b387860f240c680b281430284628409d9372208c2f8809c814326e4411809d81da055204dc65f0cc60e9a007c00f153100f64dc8266807712fc39e823b0eee351c5994039897e1cf458088e0806f1cf425f85e5022d003e0078a910e72379c544800f15221ce44158a6f14fa222c3148a9c801f2a6401b800f19b62a0201bca99007200f45508037151a065401d403d82f621d43d18a8501ca2a7201dc88b153900e644a8a94806f003c6978a80801f2a640078aa1006e32c2007ca99007a003c54285750072192c2e1899b13a23394507803b1512027454a8f7b0c3a2a7201dc03d001e2a142ba80390c96170c6728a0f0b62053c007803b006e1bdc3d387a9152a224c04d8a8d0e4612d4536409b91261ad41b389f5100a157c52887668077003c5428575006e1bdc01d8039007a2a6404d8a9d0142170c4cd89d119f61c3454687a706ce045455087a9152a187454488931da104563d180e58c3a2a22050c64b0c7601f43d18a8881372a6404d8f7b152a003c54285750b6200e401e888910ea2a84776811511a5026e0078a850aea00ec01c803d1e8e2a343538c3c801f2a640bd8aa1006e1bdc5238583013617ac0508a95001e2a740ca80e4801f291c2f58889001d03967ed8a8c8143264c523409b82f62a8401b8a890c82026c4cd8ce513a2283c04e89751529027601d803d0f523684387409b82f62a845448641007200f42e04037953200dc3a58a94806f026c546803714e22a6404e8a890f462a840ca891d1539027601e803b0e3e026c5468cfb13a2284435389d9102615d4542817b1b3e2a8204dc745153100de54c871f007600f45468cfb139a274c4e088b70ea21d2c54a8a8d0e3e29b401b8d87075e1dcc53481851539022640f86b90d6e0e5203dcf0516b101e64de8b2080ef0af415a817902de140403a406b8e9e3b8202ac1db1f9e27f2029c45705420a8c12e901e80a31c1451a8768804b0064012851900950066029805100aa01dc03c807b15aa022452780e515b202845608495148e00642f58a2f00d6027200ccad5011202845608a4701ca2b6424a809b157a01dc03c805300f6014402a8a4f00322aa456282071c1626bc6318d450f52292c56840a181ca2b64050861d158901ae56a801900d62aa2072cad5111600643248aa881432b5400c8d7d15510276102819515a1026e00c8aa9190a2b52044c28310a200645548ad50e76064456c8835050e2af40448aad105e026c56281b5040e02844d7841718c6419c42b8ab10f4e107435d8ab50e26372c1a383f5198a1204060837a81372b5400c85d11551022600c8aa915aa286c2fa8ad500322aa404d8ab114360a1c55e828303222b6441a8851158a06d405089b1082e02245fa8ab481370a1c55e828310a200645548ad50e76026c04e80e5148a218450d8aa5036a040c1d58141136503961438abd03222b64141801915522b5439d8ab905162b042218ab501ca0fac20e8a0d05d224545528a7915890a2e0c8862115b10a1e56a85e315aa006450d8aa8814302740508207052a33ca141cadd15aa006465f8aa884db16b4253849f17be273a11ec5231fb508e61968eca844f1d241188379104233044dc421f809a07943f08ef7038e22fa10ac17300e9082e0f285f70e921f840268e61041e04641a5807503422a8c1d3855b1dc60cba103c63b0c821252101c35112690806519822301e9074e07384970951049e1a6902e813f0d14093401995aa006456e849503a62b1430c82ef1571006604f8ad91ef609dc4288019159207be53281d8803301dc03c805300f6))))) (q (q (q (ReplayFast.packedGroup 6 0x64e4c489331e91042e3a68048810326ec1f940498dea042c02485e3010229ac0c940998d4e3272024c0490103042c1048443010235f407990fe8093042c1048443148e02045d88b7722362e448638247168222d457c804902060262123c4430bf61f22104c10b04120a64612417982f20f72122c7b1048e06a2085c549021502665a0873b01022ec43c0809914ee245433a8a0f095635bc7e886bb1df907be5819002821729bc5d4810b15f207bc5cd80811762296c5d188270d4e1c84144827f200e338458982c716ee234c5a78a0f049209146b583c4858f00c40408bb103de17bc0858ce1009e2c4c1448b9b17522e8c39086a7104e2e441638a0f1ad63f0c6ba88af09562d0411f8c4b1b8a20b4093812521b219f41a2853d1c5a3a5c74c8e05219e048a1e2c557051a003c01a43958aaa01844c142898bde326c04081ef0bde160c5cd8ba917461c844138b1305122cac87f838510e62d021c2c6a7176635d2144cb1301022ec40f7858317362ea45d187210d4e209c0858af909263a8c5a083ad049635d44e98df51a6a2d541a38e9d011629ca085c93d138e1ce408580310be637dc79481ef01020a2486c834501da31445398d2d1c590a265d185f31bee2ea40f78b9b01022ec409388eb047e2ddc5a788731709042e58985f303de2e6c0408bb116820e145d1824b02163ca45c88895175222bc4e689d114220b1c2c18b2505122caa1c7c3950d150e1639c89c683df02040f785e303a90c162c08fda83df0204532840d03de2d045bb874517621e0c57c81031bce2e4455d8ce5141e33cc53b82d5888608220f7c08103de0aae31a820314de07620f7c7451bce299452387ac83ab37dc68481ee829305ec35d87cb0e2a1c4c25e84b90a42047e1828864810337ec0bd87a312c501e639c875111020e3c0b6403383f209ba00bc08108c1005631c816d1dda01f400a85830e66005c26886b509b20b5436f88250f02140c4dc82ab026d005631c816d1dda00cc183863902da3bb4221878100661aec03e81d500f2001c506811f002a1cb437781d90406111c2418a390bea2f4a08fc63902da01f477684430f02075403c8693006642e46418787227a27ec638811f070a120a08fc149023d0e1631c816d1dda00cc39d807d08861e040038a0d07d61aec20e8bd3078a1e9c33841d58d2618e40b68eed08861e0403e8835190626e41c290b90ee607541f284092096211428189fb18e2352c30980932166057456f8da309051cce85c873314de1cfa3c3cb3d0f011cfe4288eed0c724314068819512ea4302399c8511dda18e422190490b060ad439990c5032a152486047338d76084428586e9088a1eaa0eac639006605ec18386bb190626e41bc81d5044603ca349c6931719124e523858309250f164288eed0c723c0441c8de907891366221858309b226b20c8c19116a51b3e7bf83471db6298229dc5810bb61b3c7bf85db0a763fc45a9455989822f8a29dc53b08fa156233cc0e11302055a2acd02d04822fea29dcecf0e9a04da23ec0eb08f913c66d984bf0cda0a6a047c40b011e2132202c819066e0ce436c800d1f19022625280891b8d0f3640f85a8875345641d1427584ea2f443df8768860312f42ae84f0837f06dc0df8158853f00344b740a5809a0a841d3825f053e029216dc11913f90a86026830100ea14ec24b829f04b64564593429f853e0b6c15043018942156427941139dc6044c0a281bd02b10bfe5c1804584fe0bfc0228b8485ff09fc3d1884104120bbc13fc7c716f609fc018851a850b1ec4202427f8f8e2dec44b8b1f04fe37f45c0427f850a1e0403e83010fb609fa142c28507ca0c04583879316fa19e458f821910062e143e38b7b00fa225c1fb83cd17021cfc3b98477075e0ea45768b35024e10ac17f8e88879b1f1c30f8b7a850b19e458f87c716f60c04583879316fa212c42f8b350e661dc414284170f0e204a142c85f10961f1c5bd88930e6630bc0f183cd06023c4423183130ffa0a143e98b7e8e671f9c399842d057632b23f3c7c716f6212c44988330f7210bc0ef8b7f08c60c4c142473390961f1c5bd88930ff20c4c1428b7f0e663b42142c679163e0c04583885f166a0ea419987c716f6212c415879316fa08643f386a704960a1448b89c11ee626847fb8b5b0ad6122485e47f9a1ba157c2b287f9074d217e3e38b7b1096224c0f6ccc7085607b4700484b8f8e2dec4018b850f262df45c0889700fa065404b8b7e8cf31e4c3e38b7b06020d1c1fa8991163200c433c482b86022c1c3c98b7d0e46204e6088b7e90071f1c0348b7a8fcf01f480380691ddd1f1e3f38b810f8e15245ad47e780fa1e4c5be8ff1170a06545bf87c714de2d6a3e8c7af05d11f1e03e879316fa1f1c5bf8ff1170a065437a8b808f8f1ce43e347c981e62ce23e3c6830b2a31ac10443019fe20c0470b8c9a8f77403442c47938f26222c44b87ad94ca08223cbc42310bd10de3cb8db8871f228c54787a3086e0e3a3cbc3bf1aa91e4e28f87930c6a2e023c9ce3f0fb62bc40ec42e785ce0d5234bc3471de51a5604a80910289094e16b8c6504a5008634a869700411dde1d68c16869f222c7944283869e0a0a3b0c08b23e23faa3acc4a518063f6a3a3c63920824302393c34518a11c4604585a88e0b1aec37446f981da3b9460080f48dd3) (q (ReplayFast.packedGroup 6 0x331406382b50bde0b1a017c0bd005d031e0098cc5018e032c74e80bd07c5032e0638013198a03d4410834706aa1dbc23c85a50be6377c68d8b48818f004c66280f51ef900be2f783cc8027031c1ea8013043a1aec3528e9d02fe0bfc07a89ad017a0f2c20b802f02223fc4218837b1c3a152403e8a130fee0ccc7424013818e0f5474e83d70ebe1b0c2c184e700e22dac7f880e90196004c3e6836713d1032e3af85810862160c7f8900700fa031c27383d501d2065c17f856b0d863a741eb815d185a081427a8539033e3bb4303899d141a21f2063c0cb0ebe0af4063890501d1031e06380cb10c60af4361875f05fe292402480e908620fe42279033089a112c5ed8c2f0a4a41cc3e6869f0531032e07a8209018e0bfc20b802f02223fc42178431200e038453a821101961a9435d844f1e5220b465d812d0bd619dc13740e188623fc402480e9018e0bfc74e86c10a0e0f4c3b7876d0dd21ef41b3861d00620d5a065c02f022210c40638ff1085e03a407a820906aa29d410883e10d4a1aec15a875b0eca03840658e1d030604b2070d00705fe105c45d911f01c201d4137853d0a8e14a42d18349192219da137cc310a92284c47b88b90fed08261a38e9d07ea0dec431808a833f17ac34d40c78b061d7c23680e8805f00bc4398209018d060e07a85f3171504ee361813a818f031c50c8048818f09bc09380c70c6a00bc1a6819f0d6a087415e8372818f09bc1a680c7020a22540c140c784de031c42082ff053318741ab426f805e049c13480f50cf506e62c0867a818f00c4017c443099212541048a1900920114220834d024e331c01791590d82031c0c1899f112a0d9c09940c7916a00be50c8cc7024e10ac22184c9092a11041a68023005e0f8c1378bff060e031c08a8feb03720a6423244c9841228640248045129634bc7108132892b164c80544839d0201d2223c6c10eb605cc1f0444194320124022812a886f1e045a9440d9f060a2a1f9c34507461f042ef426d8b5a09b425386eb2369021e361808687cf003446c43d18a2e12421e2c33905f90efe20b83511c790d4e4e280b2867f21ec6038a8f0da10cf62f882c6861f154c358430387ea0d1c1bd42f9988e36b40e1819b003509c613886c6858f03d40b282c6857f03d40b282be85b70d342144215861e07242a583a680ef0aec15a8077074e13f42838214859315845fd40e9885a03a2154c77d0529088e1a28ae708ba21bc0dc8ade83f70d14149824911320f9c34c81fb089a021407a8bc1057d07ee1a28293065a117c1bc8ae7044607ec07a867e852307942f683e720960282144cbfd059e12ca139cbbf11ad02962f8847d051209cc02680a50542207c2c285810d1213bc26442738be21d3c139428983b60b6a11ac5f10df107f60838400838328c416b41bb9f360cf41c8419d9f3609520a4c7e50552125209dc3532061030e47984d6800b1cbc359898b02760be462f800511761742002c72f0d66262c3c28005094a34cc3ab813b0e5e12943cf84b901860a4438b413b8e5e1acc002814902522092061c0052136129439786b31316030c69985390275052639786b3094a1e7c7a981fd0d662094002c4a5033a16bc0dd8523094a1bc4397879f078a08d449f86b30e32262c3c685ef0bd21e9c25581490b02160c2b59007000a2ebc42b8a0f19ca16ec5ba41bb90460b220cec72f0d66262c29184a50de21e7c1e28235127e16840ce84a50f361fcc07584d2833b1684291872f094a1acc4c5819d0382240a0cec5a1033a1e8c0ea419d894a1bc4291872f0f3e0f1411a893f0606208c359898b03761e3c62f833f033a11720ddc5a10a461294378872f0f3e0f1411a893f1c661acc4c583bf16de06ec27981c18512013a0ddc1bb03822d1450e8d250fe615a419f869d07c20f4487042c98e5e1acc16484a50de21cbc3cf826304d208d407a8d5a878b129407a822b0f3d0dce3b6876909c6151476042f98d7213a2112c2250e623f2a163c0f50b4a16a425088bb00e90afe07a871084cb0cb43dc851d052615fc05b42538d4e33ec17c825283af1aec21b411183ae17bc0888dfb168504460888ff11681044608881d7058e2cec420854904c904460eb82c702220afc02787450bde129474a875883af0b1c59880450216291c0eb42c794de2cc40228d5716810afe6708b31008a24445a04111916a04441638895014e17cc6408a65057d0b1e7948111943e2cc40228110811317c404442c186661de2153c08312610a260758c5e84ff1d0425285e90ace08f42694273854207a41d34271862e10f2124c5650abe2b9c56d424788ba200423040f781ee26020a9c15305822bf2022ccd1008907b6138827312460c346624183885607b41d0839f07f2060c6d6802f04dd06d62f1878100fa29ac0da40458c5201120c9c2271b86128c82540458b2a091c3a2827f16420a243c18aef17e6092459b8333075607540228d2f1a3200541b98193132a334a124c2470dea1654144824903b10a2628f824684ff091c3a28cb1048e1d1437a859501e608c4113904b14120112124c2030089091e2ca82470e72291c15342478dea21041238cb106ad091e2ca82a712961bd40bd807d0b2a110c5b68015048e212459b8a0f19ca334c45a8aee841327c44408441024e331c2a58fa2808b165452386210089) (ReplayFast.packedGroup 6 0x43a1ccc7430c850e060028758801f039c1d440038006003a1bdc74f16450dd640f848480af1cf402b4035907600d2015c02b09690dce2198fa685b72b9c16d43678d8215621abc5f108f90c0639a830086a31af48404187868e061a1a7c5810ce50d262eb847a8653160456743238be20e0218bc5e91965083e3a4820e860f17a429f40df8e62037a0f4c74f03d10be635d8a4285df1aec2224077857a01da086c7910219057e35c815e85cf1afc47942dd8d6625f216ac4990c0109be3e2826e842b047418b843d04290aae30782fe8533184c17f421584c641341d2882101ce131484082150ba50a1e30b82fe84df1cdc1318f2319f2095e4108322847712942f885230b4908a635b86b90245082609a80d10f5205b408281eb0ae20fa44968973096214b473341cf907a216a003cda7000e2832009c013039d081e009866e840b004c2be4191802606420fcc01304750066009801883d7004c10341d9802617120eac0130cd507460098f94836f004c30d41b5802643ea0cfc01321c1065e0098ad6818b004c06241858026095a0c1c0131d2105ee0098b1082f3004c5c7416d8026295a0a9c013167d04ce0098ba68223004c44d410b80262dd2082c01316c904060098b2881e7004c57b40d180262e82064c013173102f60098bb4812f3b1421985a680fb01f416e807880fb21dc602407b80262cfc5ba8b5307722bda03cc01302f63b9c5d6406986aa05e2022c013008a0bfc41b8bac80931da403b8766808b05ec0188835026900c60098bac805f20ec30340178be21d6200ac01708c9004e0188013022201e4658401380d200c444087a3005e32c439c8097002620a450f8049008a005405e4013805e00c44288097065201a4658874b0e721d44440816d00261e04064807d030a2c5c03d8b1d15c647941dc407b8f462c5c05e888102f60bfc03d861915dd01ee0e8807a81930e0c50f8152812f228c018407d80260124022872880d3147c018c02f00fa00c40348111012e18d40ec409780261e0420e87451bce1e0c4d18d2f0092011400a8b5915d2153438082b705fe032458d40698e8a01f40098781055618d46358d2f148e076402482ff008a2d645b08b6311a61ad4506845100522c6a018c02f012e034407980130f0200c46f38136806301a407980130f021d2c0188841021604da079c0d10dea03ca068c0690ea20414635803080d31ce40348307073203ca034cd570092011439c8de716ba01a45ac807d02da004c3c08b1b026e00a41318351141a254c1cf4097805e01a40098111012e355c024804516be03446be8c110a364452068c02f008a28ec5ac807d00261e0420e833b002a2d7448a8a0f141a37fc6b78ce5181e25543178dab0c5a0ae414588b5060e25ac574854d16c617046a98fd10ee611cc40b84a9092207ac36d40978222025c7f88030817b291c114816d00261e045ac8ae90a560ee204bc069148e08a403e80130f023dec30f80491dda0114295871a80d3178c640894b1bee00c60248045026500be01782ef012e15244a585ef017a3204024803114ca03441ab8ce10c3a01a2068c0bd10e21c7c2a4894b0bde32040188a651a7e23dc024835719c2160403e816d00261e0408880e1067610740688b9f172a2c343b983ad192e21e430e86a51bde0bfa068c07d00261e04088841d067615244a585ef017a32045328d3f11ee0124670816d01a204043d489c281a301f400987810222107419d8549129602f4438871f0bde32040188a651a7e23dc6708b0f172e092c3bb89451ade27445078cfb036a12ac3a340bd99c215244a585ef1fe20754509807d017a004c5b88780817b004c31b8780812f29bc17785ef0a923fc40ea87f6805f00bc53785ef0a9234146fd882d1902225c1ab402f8b621a0c01785ef1902025c05e82fe812f17bc68280130f0233845378dfb105a04dc1a2882f164a034404b869514520a0c0fc844f1a8102f630e8048814f00a45068d44805f00bc7948895138e0d3c02480a70d06004c45a87510f06434459280bc805f33847f885ef0a92013c08885b114de00bc6fd804900261e0403e88f702060a1c0f7416d80261e0441f883d05fe05ec09a412b82f60bfa070c9b91a9212dc31d8c4a81970dd434340c78b9618ec2e74097868a29cc3b085de80d3124c17f402f8bde1d143ac4013812e004c01780690f46225c6fe81d8812f00bc0858045002604aa034c02f112e004c017810b008a01a404b8b6080d300bc085804500d21e8c03e80130c3e236a05ec61d05fd00be50c801305a9006e410844680273fc400d8013005e03d46d68583188e05741f282f905fe15ac05e80c7009220dc00a816d00fa03840658d0a81c31dc41d8887c819701f400a88370f4e13d40c186068037004c01780f51b5a160c623819b003606dc17c85eb112e1a72017c75f0196038401782108307261c42b40e19d3a0d1c06584970b5a16940cc89e6819717bc00980c702ca065a05ec0c7002616043af80bd019605cc0cb40cb8b0217640b240bd81c216043af80c70026060c03a8e1d017a032c0cbc3551b060842065c18300ea3a7424d8501019502f605e8e9d0d8214041ec4183802616042ec80e107ee053e15a83db07be20841aa913117ca11fc0a740e18b021d7c06387550eae08741088497019712dc17340c78026))) (q (ReplayFast.packedGroup 6 0x4142cf80cd09c242b40d141cb821615b4082835714c102e64cb8a0d19e60e1c5308c1306ae0412028c179009a0404199813302da1dc40228031036e1cf401b86bb0216081405c8629020a17c41238a0d10ae245467987a7086e105c662805105460c9c3d285250395091e31489c1181e26841c588450c5a18bc2bb806106c625bc24886da81730814085819502f20ccc0b688170d521aac1238c0f0c3a18a41c588450c5a18bc08282b906ca17c41d882fd02261134083815d0171091e40b8997141a288473c8cf31e1a0b5c1c38225877a0e6c2e141cb8a4e13ca0d2c037009a07942fb87e11dee47140e3873d0d3a1a6c029856123461e920cdc17710c6068c14780dd02e30f4c17f415b809a39844fe8225223e12e416a4141851e113208bc79b03c20fe412340678bca0134284811b02b60e9c03381a1154503de3c2815302020eac07980f703c2317a07bc78d022e05040888031008a040407b877102e228346078029108a10dc1f284d882e31e3408b8141022205e40188045026604d40a98101066603dc0098e7903360c841d381a508c205c420e8b2f086d05c60bc885b0c72081431e8c5f077205c422641a58ee2105c074885b10b214dc21b863d0f620b1417483eb1416440c3a98c5f11fe24845008f9f031224dc7c5836e833705e4022846708ca0b9420b80e910b6105431c82050c7a066c0a3c3b9089905063c68031022e0114099813502a604041d580f301ee1dc400981e502820e9c19081a5141a072c22e8417028d072e3b881010f1a011408b803102a60eac07981e501ee05041d38013064206945068133026a2cbc21b841d028d06966078029108a10dc1f2842d08b9051e42c87a70f52314c068414182a604041d580f303ca1e340188117008a04cc09a833301ee1dc40098277034a05040a383e519fe28044fd8d6f18c61e3c62f9033033610dc20e8753039e2ff47b785370c720b5c0e58c6501f227141cb414798be054c08083ab01e6079400980f7022e04d4099878d008a00c40a0850b141a046c085814717a6296426a84368a17054c08083ab01e60794014843702de1354324850c828f06240d2816d0f521ec43d780d105d2051c5068c0f0052259c21b82950c4613520a3c7310f4e042c0a3841d10aa10dc43e87d500d1051e42d838d0c7205c422681a303960a3c0a38224828306941998771082e03a40e4843700520fac50591030ea628345208a0110b214dc5fe8f6f126e1e9c16282e901a2317c47f8921028206247cf810b06de192c7c5411b823614262f289fc822f142400980f702a604041d580f30bfa045c03c44818c3a04aa08bc1e5110e119419083a70cce077207bc153022e04041d580f301ee199424040f782f2054c08083ab01e604ac009804d0e9203dc30c81048a131e842078c0c822f054c009811702020eac079804d0e9203dc082878d0c5200c21c7c10b0c160e3a08bcc5f02f2054c08083ab01e607943c2813301261dc4009807100de14241898117009a17dc77b4117802605e44ff8031008a054c08083ab01e6079409a85e10cbe045c06887a90a16105c20e84372066311c281843d01d6143631081048a1721645088dcd0d36153c3f441178e62131c08b450980261d240a98101075603cc009850902a604041d580f30bee054c08083ab01e607940498013009a3bda284c0950cbe06043e681408a0b01d40bb844c82831cc42f08a2d1e46097421e81408a070a3c23d42ed87d20aaa075d05f01d62b32165c3f707f2417a153c6470c8a214c42a87eb05960bb4153805a87030f2c155429782b20a5c34e4305881e019207bc5f1060a0e02033c06701ed011e2f8804689ff17941dc815b125e0bfc6148fbb09d513f61ef8766861b08e43a7832d061a06043e1805689f71d3c19680950aba2bd40c0424d849a27e2278c17705fd13be392817a89d30ec484d40178e9200140268016874309ac40883a089cf05fc22644e3803e1af4262843d090d1366074846082632264220813089af157c1f4869e89ab05f422083dd10461132269c3ab01e506ae12581aa89a31ae4712449f8d6e127c376426d81da09b2264c17f05fd12d61dc8d5889630ec468d85ad093e05fc35c8dec8933110c1ec83a6892b0ebc0794493855644dc17f42cd8be2339a126c4b112e625dc184824d059909fe13f83230f360222245c5e90479121637686f30e922872240c55b0bee1a8223fc7e50a2a1faa185cad306161352138c09b04e111f64fc8d6d11a511ee1f4831d87be0aaa09ec8350901017e2b6805e80b704f418e405980b60162208c8190b390b4e21582d2813b175c04e4049810e0122136c41104d90ca632f832888f301bc51544738bfe1a02236c5ff0cf911ae2ff859288a317fc28642ff8c2a0bfa226c61105fd05fe0bf82fe82eb05d417f444b8a0a0bfa0b8c17105fd05de0bb82fe82fb05f417f44478c1a0bfa222c4ff05fd110e33682fe8883197417f43e98cb20bfa1f1c65705fd0f7e28482fe87b319a417f43d589f60bfa1e9c50b05fd0f2e28182fe851f0a3c17f43b98b120bfa1d8c58305fd02063ed80bc80bf1904040405980b2017a1c2c723070909162118244843f17c410f43a99bba122a070c62d08d5027604e80e084cb1d3c13241fd821207f21d2c4f11ea90a862f882a0873f1614366410f8b02) (q (ReplayFast.packedGroup 6 0x1176120809d052505a639e816880370fec4268cc5205a006c07a84571e0e0f7403b81ff02e5115e1aa84b918f91146228859e83e701740f98d3488a31464069843e889f041c32643cd83a6144c8268775079910e635a87cb05ba1da408f893e84e3270463c89a121ea1b6a0f4c1e904e1108e2228528880705f4220844c86ff1584251837e878b230c1e343a587720f8c2e54395872a0e943e7809a874b0e5483c8534872b1aec25f8cc91f6e10f404d88e084ab1aec28941f383e60952176c105021615b4176432188fe0c821bfc3cb0a510b661dc88e0807312fc16c809b00710dd60bb807486c711041d3434f94c229241ee815d02e613dc303417582ea1132190c3950fd50c360bb886280d30af403442ed9e6603ca171c28f09cd0a7619b83c4852f141c0ff428398c236cc25f8fad20fa04946648c7d08da048c0278d9884eb0f4c0ff41698d760e92004c00908e205a2136c3cb05fe019e033817d106503c668d826d0342100c07882c684db40b4431825d80de0b1a10fc3b1043e16a2128c4510edd08f62a087048477112c176420181da080203fc58100fd087e1e58492841f3a74529837e8403128430141978b0203d4100825b050503061c1801308160304426406584d20a0a023c5d70479003e107879d00e233548168a611d9e14ec227845907f604d4085819f086e003c0328153008e07ba007c2770d761bdc0398197010a25e4007420f80e609b420580ed011e3a3a0ffc4970cc107863a7829c83bb26e481c808a83b7208436186c115250716411903901e903de1e5876c81830234060817b10460eb43b180f3046e329a060c08d18a205ec1d680f2809301245eb402d87ea0b9401680e9074e05f46c9406782ee051c60f817e80a31e9c09987a906c60342009c067038a08140bc801301820cb40808051052e015c3a7830d0472060478f80f710122f4412c89e5111e153c01882750d6a07fc80f91a3195a073421b868b005226c20e2c0c100a2203c009414787a61b043b3411b88461ed412887ba80d71afc6ed406780260304196810100a20a5c0a9815500ae1d3c186823900d6046c0bc81811e3e20245e8825913ca221444784fb0ac604d40188067203e051a0d7c0291fa9051e21e876b195a10dc30e83d30052260450685c71a25019e3a7820f047601d40f080668237076c08d40c180ca030409a814702b704ac2868030828f030409a82970026051c0f28887043e0d3c1908438828f030409a812b00ca00c409ec61d02f1044e2f88357006e1cf402681e5035e1f82060c06500620a5c009804d00a2044c31c80c10e921ad44c581050c5218840bc83ab03ca17dc3f0813d1c6a051c08540c1822618e4032803110a2011414b8013009a01440a981b70e7a00dc35d810b040a192c0f285f70fc20b8c34e869b1cc23bdc85680530ac211348d184d506ea030403a843704ba142c20e8715141a375a089c065006204cc42880450202014414b8013022600dc2f281b701a208f43d4810510ae2834014815b037f18a40bc415b886e18841d5411380ca00c44288297002601340a9810b022607942fb87e11dee07140e381dd0d36158409e81b70e7a014c8d1807506ae142c0828a0d0c42369c0cd8436827b0a5c2fb8065006204cc080816d00a2054c009815b047a0344082856d0c4204f422e411380ca00c4428829700260134028817908ae17c400b81b70e7a2fdc089861d07620b9422681bf074d115e0bc806500620b56314810480cb014403290d4838715bc0e5412f90421b040bf83e080cb01cc038801300ca1cf409782970026019439e8cd500e20134029902c80cb335443d8135052e01440e1817900ca18e431e8205059b0ee41c0406599aa0a5c009805100ca1d2443d82d502160b347bf81ea859b15ac2b682cd02090b5603882410592116442642c98bca01347df850880cb01cc038806519aa01cc009829700a201347b384571099019635a80648387224416a82c913b5069617283cb20020bfc15581c30349134e1ef80e8892310743a9445d875610da1dec32707ee39c21d5c6b503ca0d9407483ab07ee468a1d5c1e5070e0f2c819819b00e90e1e89a8d0b074e0a3c22082aa86cb0f7c685850286c700b435d80870ece0f7c1e983cb01d20e9c8198068862f1ec43e843138f2e39e43e8885685cb1aec3e684fc85c7013401b85f7238a3bda0adc1e50bee056a02bc057012613ea16ac891109d06be77b81c7038a0c5c03a821f00a6468a0b3c1af05d214440b38605078e249a07bc30d00d5014614b801301ee0144151c32d009a1d3c7b382e305450a5e0a984d3020106961d3903505dd02e608481070031018e31f817880a30144767801300a2018c03c40818c3a00c2031c04d03ca221c2fb859b052d014600980f700a21d340d281b680a30204009815301ee032409a80510ee22984031879506ae041405c861902f1072e35387a91e7902e61ab81e1009a04cc0cd80b90bca0ee428484ff1c6a172422640b9886e05e40b6810b040a15b448a81eb0e36283c508873d19ca37347b38c130c160c4c08387ed0fca0f1c2a887b105d10206009815301ee032409a80510266020401b81cb017220f441d843714c2018c123c1e1033502e600980f7010200dc0858179026a054c0808333019202e463c89a10d92298403181e106ae) (ReplayFast.packedGroup 6 0x54c00d840b01921e740998207181a04d412e81f9086e20f430c803500aa0344019820500a501563d4809880a7003c00d81050f3a102c606825d086e00340bc81350c3200d40c880e502f6054c07980c71376042a01ac40b0f3a303409a800d040e04cc0bd8153102e15b4085803301a21ea42f38f6e8067003407280c680373b3c006801b0f3a1e340e1401b826a006c2ca8101001e054c006817b01921e74099820701e2067c085830d0aea00cc7bf8771040a042c0bc816d0d521aac41d8035062625a41e3844f132e27041a94035941e37fc672844f053e0d4a019c30d10760fec69e8a5c8037006c7f2810502f21e7430c8032803704140bc801b0c3204aa00dc0c9020a04040bc800d02f6003c0a9816d026a1e74078810b033e017c0798619048e1312007c79d001e45ac00d400f80363f940074033801a0c340cf401b9d9e04d40078345001a027c051839f086e20f4106840b0192081c0bc8133044603443d4801b0216032c01983f3020a02ec30c83b92015006e20581790c821dea007c00d033e0e040bc83fb0856311c1a6903f0c32041419e8172801b05ac117803500a604cc00780d10f52006c05e80c902da003413b874d02f2081402a830d086e20f442b8a0f142237fc6b58dcd1ef208fc059877114c20bac0c486a700b2052436a40b3861a13640738cd51c5a213202ac00d00a61d340bc80c9001e02f409980d10f52006c353810b0aea20ec4698b4f08fa283c5068a11047e12bc2568dff133a37347c189a1001a042c2ba874d040a0cc402a810108163b6c8164055866216540b68335080a0a7421b820d12f60fec215813b069e2132029c00d021604142b68133001e03443d480c90d4e02f40b6874d02f2081430c8de3061a12b421b883d10ae072c5078a1106860d046ff8d6b1b9a0bf43138f7900b218ac15c401b803600d6767813480370034064800f02a6034408581330f52006c3a68205006a010c2f8835702020ccc029830d043d014e2ba883b039500d6006874d040a054c08580f3020600d418681c5086e0adc080401b90a2003c006810b020a15b43a68179040a186418681ea801f095439e81530e9a05e40eb81350166335400d8043009a003c2f8835700a624045308075092e0c9c11080550319006e0bc800d021603cc081801b061a03040f784368037003408580350e021e9c20b841d003610da059c74d03ae04d40a9800d040a05e437b80c9021605b4082856d049a304c669810701e6010c0808013066618641868437107a245420e871b141e283435586a9078e35bc4aa82fd121e34d447e81f305e202ca126c00d020a05e40858ce5141e24541268436801b00340b5c32d0e9e223c1dd816a8413077c21a8464811f03a4231400d84ea102c1138275001a032c22e400d84ea102c606874d02f204cc2d88277020a023c05e80430c320ee4186800d068a43cc1b986e309bd003609a8437107a032406886a70f5204140b6815303f22f4c08d8a0f141a28446b5892719da37344fc8e5f0ae2003489f8208811f023c13ac74d067e03c20e1cf7f033d03c6078819f03861e347bf41c381e205e40e18275020a067c30c838084eb070c078853b02e6067a0e1c13501e2067c0e1825d820a05e4126c6190619070e0a980c902f6040409985810a76175c13a80d10f520e12078c22f0202070c0bc813501e2041401d80d1019218641c08437066a20f405e813304ee16c40b6825d0ae615c412689bf0c5604cc01d80d10ae61a9c0b6845305020f3c10985970db1093641e8c63186e2a9c73b824c84bb1a9c3d481cb124e1a144f08a0f054e21620e1c0f1020a04d40bc81010266004c0a9825d01a2070c3c68619061a10dc7b78a0f126e0a6c08284e301e5070e099813501a21ea4199817902da032405e86a703860c3421b883d083a3dbc0d48a0f1422093c6ff8937124e37342c58f93079e10320e1c83b0c7a070a12ec0f1006e04140bc8619018503c609a84e10a7609740a9816901a209045fd85d70192160409980ad0b52213424480f10ee2381c21b89bf18c63dba11bc3c7052a033c10d836c83af21ec39e81d684470d1411b82228593102c050429b908e213420784590591030e35d80c30e7a12fc221829a845f1ad43a489a9045e0c12273cae70741138e4cc83e50f6d0c1618287b689c31ad43c686e086171cf40524033861600cc5694237846e10a65738428847b102c077902c8197027c8798241219e032a111c345046e2b9c111826b20ad08de35d80a30b1a08f411b44df893211321cfc42b1e0d087e10f8bfb20590e061fd842b13ee0d34623903f1e0e0aec03b817d02ee05fc14783a714c201d436087670a960e0212ec58104ba175c8058ae7058e12ec037839f0c1113661d8849707a6124c2d6425d8bae45a4042825d073d05ce4fb8d1b13ee10ac1fd8c4701ea40b42d6849702e513165308f7e848f0fec12344a38772126418e40c787721aec41289b9147a0f4c26284e309be031a1a9c2191d5a145c721433b907a3dbc69a9003067610741a940c387720b9c35d80c3031a2234090847f87a60a1a18ec31d089a05f41d34471911a0a1a186c3fb08e240b4186828e88e30fec426902d09e20f4c1ef875d06aa03a478342758d762d2c41284c5018d076e1d88274838b102c0ed81c5205a03bc7518ec30cc5)))) (q (q (ReplayFast.packedGroup 6 0x249a0f7c01b103907a600d890683af006c71741cd803634020e5c01b10ad071600d88588387006c42d4111801a0442018c00d0061070600684148377006c1e441a7803621120c8c00d026a05e40188595031605c630e816a81030034040416b8b0205c403380e907b205aa0c5c00d00361a9c080803102da10dc19a802907d627345068ac7017639dc16b808305d2238c492818d032221140ec8477140227ec7cf892718e2345c0c591b8832318bc0c4418d801a006c0188101086e0fac0b6862f031221140ec84771402033c10d8dff075106263bf82a883030ec4033817109a60bfa0b8c17300ce40cc1ee817106a9056e2eb832d009a08e405282b102b505ce3c4826c82d70f7c143415b8302096433c41578bd211d48a98832813f22644198805100e157c04f415591320ec42018e5d00160fa434883a68133226404c4149803615dc2bc83091cba0f0c65b41218432390a04dc45b05f20d5404d83a70b9a048415e90ae82872f74631841d0e12073a09fc581065212fc224413b85ca1642091c01b083a34d429b81bb0381044e01283570fc201340898bf702320a841d340f18e6e1dc43dc8fd680731cdc2f4856709ba0b9c01c8c6102421f1202ac55f03c60152073c7350bd227bc8a9804f0f8a0c04728809f864a0e9a012c00d004a027c0db800d02b5035e310812a813f00340188105037e027c2658013004a02f412a8013033e049c1a68bff04d20a3a05ec0d90209027e2658025013e04d40828101003603240998207017a283406b8a01126e25040b680d900b2042c2b68a2104aa054c19981b30f2e249c17486cb0789036600686210061035e006801b006205b4319913d0c42036421b80590782042c0a98e2f14421e5c17440bd801a006c018816d181e233c0148633071618c43108437051601641e0810b02a615b419989a1087e1b2c461409f819204140128133013e25044ef8a0d001a006c09a80310ee604040b680bd02a60ccc0d987970c66033406c8a0101ae03961f7821b11d1036600d838b01af18c414a40cd80360ba418b852f03e902f60068031020218840b680cb140202f40668436817b003401883c1017a05ec1f2822c819b006c3198631126e26346ff877318762afc06c859908a20d82065c00d003600c43b9913d108a10dc1f280bc813f00340648031004a04cc082810102da18c43b986331382298c4678c79013e104422840c7862e1f9205ec42b0cf6311c147408f837e0412012c02500a7014c082407f84e6380202bc04b0546015a029c00d037e00c2025c2570a2500ae19a8333086e23ac0a9402580fa014c06881050202032401280130056012c2b5856d0ade042c2ee8707074a023c25b84bb02460e9c21989588097004c08281010096003400d86a7120e24cc018872302f602f403f86d306de0f941f58899065a117c060c42b086d02f600d80cd01ae03cc2fb804d09b607a40ab84ab021603e4494404b80361a9c48389bf1342273408086a713de03cc1d7817b0e9e203c23a832d0ee21e9c36b8e591ef100ae00680d1020a00c401587230c4205ec01ac475026220ca015c00d00360d6c1af835d06720cdc40d86a7020a00c463f803500561dfc4738452806b00343198030804b003400d8053019203443538105020200c402580250efe0fbc10d8369127224cc60d89070b2e1b6a012c04b00a60324082803501a21c8c0828101004a00340828031113218840634025801a006c0188633026a0344353816d021607442b68cf5141e26844788997139a2bac3188295004a0ba43da82fb10b218e417b91990e1e03cc2dc813e8097003400d805301a2032408280350e4605ec38f85670d4e0404018804b0efe0fbc10d838b140237fc49b86db06e2122406b80f30bee2fc2025c10100a603440648105006a1c8c0068031020a18cc06480d10d4e0414006801b066e0ce4015833302a60cd421b881b02f62264407832d08561dc4744831f08ca09c4079850f039a23c406b8025028500d609a80d10202032405e8035001a040401880c1001a00c408086331132012c2b780c787c64652025c00d00361a9c018816d1342241c47889cd141a26fc4998ac70176467414a88bd05d2069c0aa80f301ae35dc0a18219009500d6006813502020324018803501831dfc059c3ef043611da01ac0c901a21a9c08080bd001a0ce419b881b0062055407980d7006a02cc2cf40bd801a006c085856d026a0344353803102da33d404f8997139a283457580bb059e02f40e88907140226fc1c58633233a0a2a05ec56d0d4e05b419983370672100400c85bf04a61234237821918f62fb205dc01b0f6a41a2059c89f131e1dc460d880f0db208640bd409f8036270463c8c0f0fba26841c58633067200ac8e4859e80cf05dc6178066813317742b391950d461a4404d408f87c60ee42e6407f803632d202fc03302f501661f182d880a7014c082405587f2023a029c00d00621884022c8990f721aec39a85671ca21ffc3c5832500ea078c3fd84d706c500d6319802a80672264196820904dd006e022800d8e9a0032007c0e9074e077c230400d803600cc16480f3001a081411e807e801b006c01988290f3a04d43678437001e054c6d38a0f1ade104c0068191083a05ec0fc83ad1832400c7d5810a8067006c20587b7020a05e4006817b001e) (q (ReplayFast.packedGroup 6 0x54c311829500c202c44b78a0f1bfe390a004c031019204cc3b980bb02f6086423b83e5076e1aec0b6842b069a38041ed815d056a045403b8d8101e60024287822100ea05bc0a840098ee611dc1f8857501660a5414582b90012031421f80fd019e00fc1b640c59f5e087a004c5750c961dcc40c829d0dae26fc4e08c63132a25944ef829b071a095c0668009048d02ee01880c902661dcc059819502da09dc1e081530666188c3128295121e02c45078a111bfe35bc6e6817e816329640eb831680bf1aec1d8840308f605c41d3405d806203240808135015600440998773032a06dc21b819f066a44f4014805d140225045068dff17fa017c12a815280bf06cc09140118216016c01280110162192c05d805f086e039c02ac7b911320cb439b8703101a0154617405f820200c41f580071482054c062805e817703c407340b1808a016a008c05b1132042c08080c90062009406880b101b610dc0aa86230216009402d80c90202226406880b101b610dc0aa8575006202cc353816d01ca05ec10c8d8704ba11dc4df83f118c630dc4ca81e905720e3400880bb053a109c256824681cb042c012805b0192040444c80d10162036c21b832d01ca30bc0f183f908cd036e01886a702da0cd401483eb1416273450684771402155c109814903e902c606480d10216016c080802501b602c2072c80f00b5036e085857500621df43bf877101a21a9c0b688430c4a0ae4407817b0432036c14e8d9d03dd036e23480cb913217a472e85670016454c4f78eb303c620cc0278307221502c601880c90efa1dfc353805b0d0604040128595030210dc19a8029139a28342ab80bb019605ec53f80c51266073c05881e90b661c2a065c0db00b502c60188101086e0fac19a816d073a33ac0c7893318e207a468b81b50aee15e40f88421003102ae012805b0baa160409a8101019200c40b680b10166032c09981b706520394074809b02f6086423b83e5188e06e40a98333048a0edc02c85d50b02188c31282c305160ae449282af023610fc0b280aa82370ccc10c86d704ba272420f824303ed026e01283290baa160439e809a81cb04cc09a8101006210dc0cf913d007627ec0a181528197026402d40b180b603240188773013204ca02dc00d000501462408178800704d408080c900620094058820500b6000c09981b7040e1dcc05a8437036e00c406481330ee6081409a817902b602041d881db06aa01445068c0f034e0f9418e81b1028a05441ef8c2d099101460ed83550386072c12684170f4e1aec63480f500a2076c3ae84c8816b00c41f5800714820efc0a9400380b602c41028179020200c4012818b01920344001843702f2046c01840038e4605ec38f810b040a04d40bc803102da0cd401482a7132e28340a9826f0386095c0e580a501c21bec0798a010b8204e449b8003042630ea02dc0b102020324012816b036e02d401881330ee604440858205026a05e40b680cb1402280c4fd8a051bfe24dc67280e51b9a318c4db81c304ae072c14d84170f4e04840a9833302ce075c02d8219045a1b5c1b683f1102e0f1c1a580cf071d016e14d81d7059e24ac3b9805b0fda18bc1a541218d7604cc01883c1069a05ec634822d022a0f9422f40cb806204cc0ca877302da165411c862d0c5e069c30e828b052a01841f2890d12de032c5078a111bfe35bc6e6817d02a60ccc090817f925a05fc3f28ca3063105fe3d88317033a10941c8417d87621aec215834d1c02311c1ed817d00ee05fc15d8151031a0aaa065c0310266187411c816d0c5a18bc14a81670196054a0c6c3a704463aea05ac1330216081409a8179020200c421b819f0052001c4cb8a0d02a639dc5fe81cb0536098c17482d70f4e39d40c680b482d702c4102813502f20324018802502d6062e0c581d9823610da0c5c135020200c400381370096054a0b5c0310b2a03440c5811b8c3a0602058c025016206dc08d8169040d046e06480b1036e0404012803102f2046c21b85810d7618740b5817185760bbc1e9821082d71874251415b84c21f3c21682bb0621046e0188133227a00a454f8a01128228340bd8dff007604d401881950ee6054c73b8bfd024502c601280c9023602c438f813502f21bdc391817b02b60404018816b02e203cc391817b065a1a9c080803102da10dc0ec83350052282c0678a0d140209bc73b893703ea30ec1068213054e054c0f0825f054618f42bd825700310a8e2d8859507ce126423482a2854f00a44a081af0dfa34d2151d169195e2b9a0c8c031005228340e78007082e45a40a9416b806205b40c88437010205aa150c34d198e0dcc40841918efa1dfc014862f141a06241378e7707660ba43da81c4823700940648191016302c4068401b8036046a004c01b0011059e00d831280f7006c0b34079803601ea006c00d00f1091600d8244853f006c64e429b80362882140c00d13d109d600d84cc80b7006c02d427380363c82138c01b0a2109be00d8aa684db006c575425d8036297212cc01b0fe1095e00d82fa84a7006c33a4139803604e20d4c01b0351093600d887c83a3006c0e841b7801a06da0dac01b0369091e00d8fc88367006c0d9423f8036259a008c01b002108f600d88b08473006c1c5422f803633d2111c00d18dd08860068a82843f006c46e41f58036) (ReplayFast.packedGroup 6 0x1c7c08980f300ae10dc19981830136042c08185750c4a188c03b8a59141e24dc6b781f5058202a411b80ae80ef192c2ba86bb06661bdc0b680310f4e1ec43d787df08ae01dc5078d6f19ca07d411e80ff0d5201fa03bc64b0ee6070c0588417052a31a411c83ef04360a941688a06804f05b40188001026600240ea8025000604d400c810100aa054c34180c90e3e044c079805700be10da00cc031004e0414310801880571ad43c783cb06ca0e1a00cc101000204cc09a8027020a00ac00c8437021615b406887a9036e000c341816d006200e40bd84ef00c2005c0a9833304960914319829f03521abc212807b13c228045078a3f00ee0a6c044407b9ade35ac05481fd0e19005e8198017056a004201cc03901760184819807503c605dc0d1801d90c635a400e80bf10ba01b2030c78f06fd006608580d102da00c419a802907d628340198bfd05360a24500893703a20dac35686af01a60062026c3e300c211e41e983df01d201ea015c0010056009c08281b70006177406c8061009a134c23c404d877201841fb804c80c30ee41f182cd0a0900ae0138105026a000409980d10f520404018819f086e00a40d78a0d02a6072c0e28639082e45a4042843d0c420f4c1554027826a00040db80030056042c01380c502f600bc079802701a200040db81350266040427488d3141e35bc03080b302a5018600081b7094a17a4215909b0b5e03d468d8dac805f000409980d10216018446985750c9628344ce86b50646129462f84850eda163437984f501d200bc0ae8dad134d00ae00081b7000617542c08027059602b4000813301a2032c0bd80030b0206dc2ea8027059604d43d48101005623ac0758153049606a420b804c8197000c062c001091606da05dc791077902b62c085d5159a3c2468d835510c60f8445d82b520bd009e00081b70916067a001c17900620b5401380050005029e01883c10e3a10dc3d380a6804f000c0bc8001026a04cc080816d006203443d480bb02f613bc0cf80ad021635145078a0d142218a46b78d6b181e37340828831051a18bc11f830f05160ae4254829d03ea106c0a9861d018212c41d880271d521132060c61d07623ffa056c17900620b5400184a5015902ee09a8001026603443d4800302f2040401880bb021635145068029086e18a408285230d6a1b8462f861d07f205dc278844d07be1d747418144817705e401882d5008e000a052ccc7024e0b6c1698269206603d48ac84a109f2198204fc5ed03ca0b4c09382cb04d203d204bccc705b6049c1349159051e08ea04ac2630e3a037c84481508123177405d83a481130ba418a832080f70fdc62382e280ef08fc3188633052901b6201847b074d01861d891010dc901360378791029d00e60f283ab18be0fe40cd40338ca610840e740278d6a10ac1a68c69056a005c3c784a707963f64294401786ea3ada000c017000200e4009803302f6009c025c4950201009e01c80130002005c019802701ce009200bc07d002e000401c80770025005e09a80390002004c00b817b02020ebc0bc8031070600940c2818a802f080c025400180fa00e400980010202005c07983af02f602540008017004a040401c80f3075e018200bc9ef00030004018813502f2042c102801701e601347ab82d4809b04040688025019216540b6803103b21a9c19a802907d604e450681c3039a0f0c070896914020f446ff893703ea15e418482130db60dbc06a8188802f01340008179006200e40098017026e10dc215811701120b5200bc1790062005c16a404d804a05e401880390026013409b81d8809b1d3c0524001813204d40bc804d0002020401c8013020203cc1d7817b02f200c403d843700da0b52000c1010072004c09a88eb086e0dec000404d82f204d408080390026009402680f3075e05ec048863d012e1d3c05d85d70692312c6e2855d013d025e8b4819101810246080803901e60ebc0bd80130176175c6e2849903a60dca026c11d1eba176c6c58547012e11b404881bd039205640268d7e812f3d7424c811d11d6025c21b407b885601ea05dc4b709762b9c8b4409f824a11b203fc0b9044a0b5a013c89903ca27ac03f8093086a04641048461004e0cac0d082db038101fe39586b30f8a0e9c38a88ef0abe09a4261880522b21e6c06e802680ef1f6403f4039813e01dc018803904fe1432059c3330355025644c8743065a082404a40ab805228344a08335083a06bc0d98e7b04e1027e03b803911321d042b3809503be110434f40958f0a027a03fc1ad143a3e1a03bc07700a501ee1dc8cc7054201ec8b482292066112c260849d090d01ee21588eb00fd01b62c087430d6a1e1403684d1093e129c0c883990c7218f40ba40779eae00e202dc34d1acd00e603e803880af0ccc3b9913d005212440d78007083a28044a08a0d05ea1ebc881858f00f501562f483cc807301dc09a805b004a039c02a804b02a6015c01c810a80ef0024068805b004a0324391806182ae05ea02ecbeb0905015602a843680af00c408080291282163c02b80f28073009401c805a801717a42b3800b22a627bc72e81e3009e11cc2a38c2f1d2e032a01fc0950f7a1fe2008c42b1b1d0026055810b026a016c08080c9006205b40128595002204cc0db87730166017402f80bb02f6086423b83f10012))) (q (ReplayFast.packedGroup 6 0x1b608e811500d9003e44c811d016a003a024c049027e030c6174115816a0a3c15e8863188e111c38280e880d30ec405b80b501de04fc0a0844503fd017635d80b7024a0872024c04901d204fc061805c805b0ec405b80b5025e050c051802c807f02d408a842f00d1004605a80110146045a007cc87065a003c0f18c2f007d047621682bb0239051605b817301dd021e05b86bb0f96021c10e412f816e0ec4412402d8d8604ba000c02d0001050e107800080930124000414183ba000209fc303000104ee7b68000826f3754000412984920002093c291000104962d58000824714c400041218bf2000208fc2790001047634b8000823738140004119844e000201ec03d000102860508000822f35040004115830e0002086c10d0001044e3938000821f04a4000410195be000207fcca10001038e07180008117022c00040fd8a66000207bc9b9000103c616e800081df0a4c00040ed9b960002075ca9b0001039e6a4800081cb34fc00040e19cfa000206fcfdd00010376433800081b7444400040d9a096000206ad09f0001034e5e48000819f3b6c00040cd9d460002065ce55000103166c98000818703bc00040c181da000205fc345000102ee1bc8000800f001c1da40b7868e000205ac3f5000102ce2038000815f08cc000408d84560002033c001068e019c04680ae816300041d891b2815f0a3c17f806d0796161a046c00100ce0af443186c307fa1e2407b4037806e000202ac001068a413c13c402b80aa0f7c140802b0a05007e00081a707ca006480c801f03b9015e000808d03b6015c05b40ad96a20002055c265000102a6000834509cd029e4198c2f1015029600088991cba006400f8eb3060e412c8678e04813f000404f8027068a2264192832b013a01d43eb813108aa0e9c1ea89a50531027e0008249113207944f5869f013b0fa41b14015802a000204dc001068a0a4c0cb832d094216b404e837703c2096c04d808a813b00040cb8345052612842d681dd0137111424940978e82395a04ac09d0001024e0c98000812300041dc83e3096a256c04889b90ba60f4c238409180020ee44ad85e10749022621c8000810b00042ea810e804300046a686ed0de619542d685a50116196c1bb85010041020e00085ed0df10086010831a80ff000435d80570ed2051c05189b921fa03bc159808a80ab00041a2805505ca10a203dc00107721ee435d80711d46198c1a88a2d07a61cdc08f8c2a80ef0004095872f0d661f2c08688b3127e1c4c52684bd09720942039c0010e5e1acc038828f04d208ac49f8e6d02bd01c67ce800080df000404e84ec80d7000439e86bb0f9631f403584b90cc5016e2f4813e80af0ec435d807303490156000834505ca2b9c56f8f6d04d60e840118269074e0a3c02081c708fd012e2c08c61072a04940a88282801b0ec400640478002080403a40438002039c046880e807730840004039846a000201bcd39000203b46968fdc8067010c000402f800201848258279222238140cc822b028100ae04983e91e2e0a62014c001094e0ec42d68a150b4a262c6a684e50846022a013c001113201c40f18adb09ae2b9a012c001068a01bc20491191396250a00ec00104620df40778c5f0c9d006600085e9057d00562f481fa802700041dc85dd0e0e44ec1d2400d80020d148058e9d01163f72003c3590001000e01b80c28003001c00684cb001a000c00980150002012c101817a80030054000800d000e000c0098095033e027c05e8096802b003400380030026009400a804b00aa05ea00ac0250002000c009800d000e079400a80a5033d0056012800d000e000c02a8012801b001c0018013087600540798101000e000c025817b003203140828001026604d400686c5003a10dc06c8038803b0344085856d045e1ea40b68031066a00a44cb8a0d0c6209b40e28289078628044b4898d03a2476c5f6401980060054025817b001a000c00980070062122c2868090802b001c0f28001026a003400180130062082c0cf88eb05a600bc81981050c42001c030800d800e000c0098001087606da003c00d003a000c009801902f2000408081350222001c08580a702f6067c025842b069a049c66382db04d609a48ac8015098605340a5872f1c9d00760bc8031090200c4000813301921dcc00180130032040409a8007040a0074025817b078202d421b401d804a000c009801900020c2c0cf8127198e0b6c13480f5052e4562003c0190006004c00e804b000d007600c80010006004c10a88eb033d00660bc8031090203440bc8001036e00c416a8001026604d43d481790062006430e8031020204d40858d45141a00a421b800300260074025817b0d6a005c3c786e0803b030401840198002000c009805b008e067a004c3f71865000e001863f001a000a003c03b02f5000e00c8009000600c4002850c8007002400c8003000e017c0159033003a0d9409d80e909a90076015903318be078c0bb81a303360072003c0270216002400c86f7000204d409981010062067c21b8277066a00a44a08a0d00662ff414d8083058a244c47f820302a6001c80181f3067616d40fa8956804f002400c80030d06000409a8101006216c4026819f086e133c05581528013009c0b68031000204cc00481d5004a000c09a8019020201540a986830192) (q (ReplayFast.packedGroup 6 0x163c3288d6f0039002e0bc80130062001c00282d4801300c40098007000a143403940078026001c265803100a2001e0188007020a188400b4007800e00c40078013026a005c00680b709da042c325808102f217a406487730006081c0bd80e1002203cc0278153075a002420b80e9071a205425e855b141e26fc2758d6f0912002c60c4009816a17a405b8009188e0b1a00bc017002600c4082800d00da06fa00bc01303b602c400980070762003400186bb00be02d408e8001007e04441408151074e079c16f83df08c61dbc1eb82fe801b00c400b81050c42001c018816d001e005c0828437026a03243b98003040e05ec00c810b0ada0a1400d815303f210740298683003e283c5068a111ade07d460789551b9a1aa43558631001a18cc72d891f05e60a54156810703763f441c9816304fa031a00fc007006205b4007841d0006081c064877302f60a142b681d705360b3c144801d12fe280c4fd8dff1ade07d46e682750d5202e47e8839304fa09ec3f686dd091e155200dc007002602fc029802b15ce10a4080826b00ca008c04e83a7051e0a1c1e98040803300c4009810500b206fa00bc00f000e00c40b68017086e04d406487730006081c0bd801902a607e420e82850036042c325838d1d0a29043128623141a1aa435583ed051625540b0891f055a06ea00dc06f0025006600980bf0096033c04081790036019400c401b81fa044c1708046802f004c0ed80f707622ffa001c017020a00c406b8002802f004c03580038026024c00180bd0026017401880030a1a10dc09a801702a61074009873d000604d435d801b0216016c0b4401b8062006c040838d02f22834607801e802f09540094003826a004c018800300da01a404740038026005c018825502a6000c085803301e6040c13b843700ae07e4082856d00422f4c5078a0d19ca07d460782170b7e0e6c4b8863100190086007810b020a15b4079810301921ec43d7801d1ade33940fa8fd105da150c3f7401d801e00c40b68a01141e075c144401b801e00c400987710ee603c406440178dee004a00ac6b5016a10c462380ec8027004c095808100c5004e0038031002600540db850d000e1ad424584a50bd2008462f80c30b5d004e003800f01a206dc00a8013021613a4082813500c2036408c817b09de006c003806101b20464274802f023e015406d8017004a013c37381210d1a1a3c279401b82a6092c046800f006205b40a987a9086e07e47b7841d141e28346b78ce51ad6303c1cb84b30212106200bc0d90d6a046c08f805501b6005c06986df07a6038a009c00f0036004c0a983e3026a1ea40268061086e07e406c8f6f083a04645078a1102f613bc6b78dcd0fc61ddc2a7832f01e5006e007801302a60f8c2ee80e7026a1ea43b886b5009a018401d80d902f6092c00d83ad017603cc05780d4802b00c40bc861d006205e400a82d48037054c21b81f9231500560078031000e00540a9817901a204d43d481b7007203cc00d810b040a35140818a0f1ade33942de881b035600740bd401b800e0ec437f81b6802b001c018811102f206dc012811f05aa001c0db878f0051003e00381328017206436a40078062002c0828621001e0114003400f8062023c005c007000a01f400580070d761ee4024400b8016010c003400b801e05ec0bc8437026a002c07980c9002a054c0fc83ad004e006c582810a804f00c40b683ad083a18f46d38a0f141a35bc60783911a8618b472d862f048603ec14582b9083e10fc38d401b80f6001a00ac00f0016001c00a806501ea01c200ac007017e033c05485810f86131c66480df011630bc1b3850709361dac05180da801701f4018812702f21874018800f0016054c0708437026a1074093801501ca081452083e50141005600387710f7201fa007c0ab000d002e09381790182001c05f811301fa1f6406f8e2901663dac01b80e5210604ec1d18135021612ac20b80f904a5001e03e80070f0a1ad43a0879900ea043406c803c800f001c05e80070036005400780991132002a00ac031000e143421b801b000e034406486a7026a049c0798027021615d400a817b005a054c0fc841d075a09ca016c127009e029200ac007026a009c085864b0aea006c09380d101921a9c00a8078804f026400dc031027a001e00380670036041400380d101921a9c09a8437004e054c20e802d02f6092c04c810b0ada09641d689ef01e500b601a8006804f006c0038129004e2264098809f014d006e00383b1019a0062003c03102f20b54003802d000e0ec40a24007806205e400382d4801b00c40b680c90c66396c1454007801a07e40a9843702f2032409a80d1000e05ec391824b003603cc072810b040a24540f58a0f1ade35ac7e885b719f5006e018816d01921c8c00d824b083a0eb43bb81a9128235bc3d989c1141e37e4316862f1cee0ffa003c03102da00340fc8153086e05e4064813501a209dc04a810b040a245409c81eb141e28342bc8d6f181e18b472d862f05160b0c1798951049e34d47e88103000d025604a824101dd0036018817905aa026c006408d819604da03ac6b7012d00f601e8074810f02dc6ac80f5011a021c3c780dd18bd03b621e80ec81d71ad405b80b5188e0872065c28f01d6032c0f640c5a06602dc06283db02ee46a206ec0c301b9) (ReplayFast.packedGroup 3 0x13000e000400280870012022462f80b71ab204ac00186bb023a005407f8e1308d605bc1c44001826a00c4000850d000200240a9800b0216001400380e101e6040c380841701d5000600980310012002c00280b5016e001c08a800100da1e3c62f879102f203140bb80d5085e03a4431812d07be02b42618cd705a9002e0098005016e001c09187f4800b004c0038077026a10dc00481530016001405e8013000e000c0bd808301e6099c042810a800b004c005800902a604d421b80070122042c0098007000605ec397800500c20434087810501aa15b407983ad1376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h46 h58 h59 h60 h64 h92 h96 h100 h117 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2900,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3876,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,(R u46 Z2280 46)⟩,⟨⟨(R u7 Z297 7),(R u96 Z3297 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z966,Z3959,Z966,Z966⟩,(R u65 Z1681 65),Z2434⟩,⟨⟨Z481,Z3469,Z481,Z481⟩,⟨(R u71 Z1144 71),Z4034,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u117 Z1884 117),Z2607⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4136,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u121 Z2093 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2943 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3900,Z872,Z872⟩,Z1550,(R u46 Z2335 46)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3319,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1002 u92 92),Z3977,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u100 Z1730 100),Z2486⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,⟨(R u96 Z1194 96),Z4055,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1941 70),Z2648⟩,⟨⟨(R u70 Z676 70),Z3733,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R (R Z1371 u92 92) u123 123),(R Z4155 u60 60),(R (R Z1371 u92 92) u123 123),(R (R Z1371 u92 92) u123 123)⟩,Z2147,Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3158,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z3920,Z899,Z899⟩,Z1573,Z2388⟩,⟨⟨(R u65 Z403 65),Z3372,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,Z1783,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R Z552 u44 44),Z3574,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1234 57),Z4075,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1997 71),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z726 71),Z3776,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1445,(R (R Z2195 u44 44) u59 59),Z2837⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3245,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z931,Z3938,Z931,Z931⟩,(R u96 (R Z1636 u92 92) 96),Z2414⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u70 Z1100 70),Z4015,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1840 100),Z2570⟩,⟨⟨Z590,Z3610,Z590,Z590⟩,⟨Z1277,Z4117,Z1277,Z1277⟩,(R u100 Z2048 100),(R u117 Z2739 117)⟩,⟨⟨(R u96 Z777 96),Z3828,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1479 u125 125),Z2256,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2908,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z837 65),Z3880,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1519 96),Z2313⟩,⟨⟨(R u71 Z303 71),Z3302,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z975,Z3963,Z975,Z975⟩,Z1693,(R u46 Z2450 46)⟩,⟨⟨Z493,Z3491,Z493,Z493⟩,⟨(R u71 Z1152 71),Z4040,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u117 Z1892 117),(R Z2616 u59 59)⟩,⟨⟨Z633,Z3707,Z633,Z633⟩,⟨Z1330,Z4140,Z1330,Z1330⟩,(R u121 Z2102 121),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3099 u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3904,Z878,Z878⟩,(R Z1558 u32 32),(R u46 Z2341 46)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3324,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1009,Z3981,Z1009,Z1009⟩,Z1744,(R u57 Z2496 57)⟩,⟨⟨Z522,Z3534,Z522,Z522⟩,⟨Z1202,(R Z4060 u60 60),Z1202,Z1202⟩,(R Z1952 u110 110),(R (R Z2671 u36 36) u60 60)⟩,⟨⟨(R u7 Z695 7),Z3749,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1377,Z4163,Z1377,Z1377⟩,(R (R Z2166 u110 110) u122 122),Z2811⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3206 u122 122) u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z905,Z3924,Z905,Z905⟩,Z1586,Z2393⟩,⟨⟨(R u65 Z411 65),Z3378,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4001,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1798,Z2544⟩,⟨⟨Z557,Z3579,Z557,Z557⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2003 71),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z732 71),Z3783,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1454,Z2214,Z2841⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3258 u123 123) u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z939,Z3943,Z939,Z939⟩,Z1640,Z2419⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨Z1110,Z4021,Z1110,Z1110⟩,(R u100 Z1846 100),Z2583⟩,⟨⟨(R Z601 u5 5),Z3633,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4122,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2061,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z792,Z3835,Z792,Z792⟩,Z1487,(R u100 Z2260 100),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2923 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3884,Z849,Z849⟩,Z1525,(R (R Z2325 u110 110) u125 125)⟩,⟨⟨(R u71 Z311 71),(R u96 Z3306 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z980,Z3967,Z980,Z980⟩,(R Z1715 u36 36),Z2470⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨Z1158,(R Z4045 u60 60),Z1158,Z1158⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨(R u6 Z650 6),Z3713,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z4145,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u121 Z2109 121),(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3103 u92 92) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3908,Z886,Z886⟩,(R u96 Z1564 96),(R u46 Z2346 46)⟩,⟨⟨(R u1 Z377 1),Z3333,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u117 Z1034 117),Z3985,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R Z1768 u36 36),(R Z2511 u53 53)⟩,⟨⟨Z527,Z3550,Z527,Z527⟩,⟨Z1216,Z4066,Z1216,Z1216⟩,(R u7 Z1968 7),Z2677⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1398 u32 32) u60 60),Z4167,(R (R Z1398 u32 32) u60 60),(R (R Z1398 u32 32) u60 60)⟩,Z2170,Z2815⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3211,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z916,Z3928,Z916,Z916⟩,(R u96 Z1621 96),Z2399⟩,⟨⟨Z428,Z3385,Z428,Z428⟩,⟨Z1079,Z4007,Z1079,Z1079⟩,(R u100 Z1830 100),Z2551⟩,⟨⟨(R Z574 u92 92),Z3586,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u121 Z1258 121),Z4086,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z2019,(R u100 Z2693 100)⟩,⟨⟨Z752,Z3789,Z752,Z752⟩,Z1462,(R Z2221 u123 123),(R u117 Z2846 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3262 u123 123),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z948,Z3947,Z948,Z948⟩,(R u1 Z1653 1),Z2424⟩,⟨⟨Z468,Z3433,Z468,Z468⟩,⟨(R u7 Z1122 7),Z4025,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1850 100),(R Z2591 u122 122)⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4126,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u57 Z2072 57),Z2753⟩,⟨⟨(R u1 Z804 1),Z3841,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1500,(R u100 Z2264 100),Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2927 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3896,Z860,Z860⟩,Z1545,(R u46 Z2330 46)⟩,⟨⟨Z315,(R u96 Z3310 96),Z315,Z315⟩,⟨Z990,(R Z3973 u60 60),Z990,Z990⟩,(R u100 Z1722 100),(R Z2482 u110 110)⟩,⟨⟨Z506,Z3510,Z506,Z506⟩,⟨(R Z1184 u32 32),Z4049,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1924 6),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3719,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1359,(R Z4150 u60 60),Z1359,Z1359⟩,(R u46 Z2124 46),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3912,Z895,Z895⟩,(R u96 Z1569 96),Z2382⟩,⟨⟨Z391,Z3341,Z391,Z391⟩,⟨(R u117 Z1043 117),Z3993,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1775 100),(R u121 Z2523 121)⟩,⟨⟨Z533,Z3568,Z533,Z533⟩,⟨(R u57 Z1226 57),Z4070,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1988 71),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,Z2188,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3233 u59 59) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,(R Z3934 u60 60),Z925,Z925⟩,(R u96 Z1629 96),Z2410⟩,⟨⟨Z440,Z3403,Z440,Z440⟩,⟨(R u70 Z1093 70),Z4011,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1834 100),(R Z2565 u58 58)⟩,⟨⟨(R Z578 u92 92),Z3595,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨Z1269,Z4113,Z1269,Z1269⟩,(R u100 Z2038 100),(R u117 Z2730 117)⟩,⟨⟨Z769,Z3823,Z769,Z769⟩,Z1471,Z2252,Z2857⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3293,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z952,Z3951,Z952,Z952⟩,(R u65 Z1673 65),Z2430⟩,⟨⟨Z474,Z3441,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4030,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,Z2595⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,⟨(R (R Z1317 u92 92) u122 122),Z4131,(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u57 Z2080 57),Z2767⟩,⟨⟨(R u65 Z821 65),Z3868,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),Z2268,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2903,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3877,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R u46 Z2283 46)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3298,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z972,Z3960,Z972,Z972⟩,(R u65 Z1682 65),Z2435⟩,⟨⟨Z484,Z3470,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4037,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u117 Z1886 117),Z2610⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,(R Z4137 u60 60),Z1322,Z1322⟩,(R u121 Z2096 121),(R Z2778 u53 53)⟩⟩,⟨⟨⟨Z35,(R u121 Z2944 121),Z35,Z35⟩,⟨Z873,Z3901,Z873,Z873⟩,Z1552,(R u46 Z2337 46)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3320,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1003 u92 92),Z3978,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u100 Z1731 100),(R Z2487 u110 110)⟩,⟨⟨Z516,Z3522,Z516,Z516⟩,⟨Z1196,Z4056,Z1196,Z1196⟩,(R u70 Z1944 70),Z2651⟩,⟨⟨(R Z682 u110 110),Z3735,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R (R Z1372 u92 92) u123 123),Z4156,(R (R Z1372 u92 92) u123 123),(R (R Z1372 u92 92) u123 123)⟩,Z2158,Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u46 Z3178 46),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z900,Z3921,Z900,Z900⟩,Z1575,Z2389⟩,⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z3998,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1784,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R Z553 u44 44),Z3575,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1235 57),Z4076,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1999 71),Z2686⟩,⟨⟨(R u71 Z727 71),Z3778,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1450,(R Z2196 u59 59),Z2838⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3246,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z933,Z3940,Z933,Z933⟩,(R u96 Z1637 96),Z2415⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u70 Z1102 70),Z4016,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1841 100),Z2571⟩,⟨⟨Z592,Z3613,Z592,Z592⟩,⟨Z1280,Z4119,Z1280,Z1280⟩,(R u100 Z2049 100),(R u117 Z2742 117)⟩,⟨⟨(R u96 Z781 96),Z3829,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1480 u125 125),(R u100 Z2257 100),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2909,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z840,Z3881,Z840,Z840⟩,(R u96 Z1520 96),Z2317⟩,⟨⟨(R u71 Z308 71),(R u96 Z3303 96),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z976,Z3964,Z976,Z976⟩,Z1699,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z495,Z3495,Z495,Z495⟩,⟨(R u71 Z1153 71),Z4041,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u117 Z1895 117),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3708,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1333,Z4141,Z1333,Z1333⟩,(R u121 Z2104 121),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3905,Z880,Z880⟩,(R u96 Z1561 96),(R u46 Z2342 46)⟩,⟨⟨Z368,Z3327,Z368,Z368⟩,⟨(R Z1025 u5 5),Z3982,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨Z524,Z3545,Z524,Z524⟩,⟨(R u96 Z1204 96),Z4061,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1958,Z2674⟩,⟨⟨(R u7 Z697 7),Z3756,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1378,Z4164,Z1378,Z1378⟩,(R Z2167 u122 122),Z2812⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z907,Z3925,Z907,Z907⟩,(R u96 Z1615 96),Z2394⟩,⟨⟨Z417,Z3380,Z417,Z417⟩,⟨(R u6 Z1073 6),Z4002,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1826 100),Z2545⟩,⟨⟨Z558,Z3581,Z558,Z558⟩,⟨(R u121 Z1252 121),Z4082,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2004 71),(R u100 Z2690 100)⟩,⟨⟨Z735,Z3784,Z735,Z735⟩,Z1457,(R Z2217 u123 123),(R u117 Z2843 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3259 u123 123) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z942,Z3944,Z942,Z942⟩,(R u1 Z1644 1),Z2420⟩,⟨⟨Z460,Z3425,Z460,Z460⟩,⟨(R u7 Z1116 7),Z4022,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1847 100),Z2586⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4123,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2064,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3837,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2261,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2924 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3885,Z854,Z854⟩,Z1526,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3307,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z3968,Z981,Z981⟩,(R Z1716 u36 36),Z2471⟩,⟨⟨Z501,Z3505,Z501,Z501⟩,⟨Z1163,Z4046,Z1163,Z1163⟩,(R u46 (R u6 Z1920 6) 46),(R Z2641 u123 123)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3715,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨(R Z1345 u59 59),Z4146,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2112,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3104 u92 92) u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3909,Z889,Z889⟩,(R u96 Z1565 96),(R u46 Z2348 46)⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u117 Z1037 117),Z3986,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1769 u36 36),(R u121 Z2516 121)⟩,⟨⟨Z528,Z3563,Z528,Z528⟩,⟨(R u57 Z1220 57),Z4067,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1976 7),Z2678⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1400 u32 32) u60 60),Z2181,Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3227,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z919,Z3931,Z919,Z919⟩,(R u96 Z1622 96),Z2401⟩,⟨⟨Z431,Z3386,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4008,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1831 100),Z2557⟩,⟨⟨Z575,Z3589,Z575,Z575⟩,⟨(R u121 Z1260 121),(R Z4087 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2025,Z2695⟩,⟨⟨(R Z760 u32 32),Z3792,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1465,(R Z2222 u123 123),(R u117 Z2847 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3263 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z949,Z3948,Z949,Z949⟩,(R u1 Z1655 1),Z2425⟩,⟨⟨Z469,Z3434,Z469,Z469⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1851 100),(R Z2592 u122 122)⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,⟨Z1300,Z4128,Z1300,Z1300⟩,(R u57 Z2074 57),Z2764⟩,⟨⟨(R u1 Z808 1),Z3854,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1505 u32 32),Z2265,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3897,Z863,Z863⟩,Z1546,(R u46 Z2331 46)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3311,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z998 u92 92),(R Z3974 u60 60),(R Z998 u92 92),(R Z998 u92 92)⟩,Z1724,(R Z2483 u110 110)⟩,⟨⟨Z507,Z3512,Z507,Z507⟩,⟨(R Z1187 u32 32),Z4052,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u46 (R u6 Z1925 6) 46),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3721,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1362,Z4151,Z1362,Z1362⟩,Z2126,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3917,Z896,Z896⟩,(R u96 Z1570 96),Z2383⟩,⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u117 Z1045 117),Z3994,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u100 Z1777 100),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R Z549 u44 44),Z3569,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1229 57),Z4071,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1991 71),Z2682⟩,⟨⟨(R u71 Z720 71),Z3765,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1434,(R (R Z2191 u44 44) u59 59),(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3234 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z926,Z3935,Z926,Z926⟩,(R u96 Z1633 96),Z2411⟩,⟨⟨Z443,Z3408,Z443,Z443⟩,⟨(R u70 Z1095 70),Z4012,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1836 100),(R Z2566 u58 58)⟩,⟨⟨(R Z579 u92 92),Z3596,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨Z1270,Z4114,Z1270,Z1270⟩,(R u100 Z2042 100),(R u117 Z2733 117)⟩,⟨⟨(R u96 Z771 96),Z3824,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1476 u125 125),Z2253,Z2859⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u96 Z3294 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z953,Z3952,Z953,Z953⟩,(R u65 Z1675 65),Z2431⟩,⟨⟨Z477,Z3443,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4031,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,Z2600⟩,⟨⟨Z619,Z3665,Z619,Z619⟩,⟨(R (R Z1318 u92 92) u122 122),Z4132,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u57 Z2081 57),Z2768⟩,⟨⟨(R u65 Z824 65),Z3873,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),(R u100 Z2269 100),Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2906,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z834 65),Z3878,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1517,Z2289⟩,⟨⟨(R u71 Z301 71),(R u96 Z3299 96),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z973,Z3961,Z973,Z973⟩,(R u65 Z1684 65),(R u46 Z2437 46)⟩,⟨⟨Z487,Z3472,Z487,Z487⟩,⟨(R u71 Z1148 71),Z4038,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2613⟩,⟨⟨(R Z631 u69 69),Z3697,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1325,Z4138,Z1325,Z1325⟩,(R u121 Z2098 121),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3902,Z875,Z875⟩,Z1553,(R u46 Z2339 46)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3321,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1004,Z3979,Z1004,Z1004⟩,(R u100 Z1733 100),Z2488⟩,⟨⟨Z519,Z3524,Z519,Z519⟩,⟨(R u96 Z1198 96),Z4057,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1947 70),Z2654⟩,⟨⟨Z686,Z3739,Z686,Z686⟩,⟨(R (R Z1373 u92 92) u123 123),Z4157,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R (R Z2164 u110 110) u122 122),Z2805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3180 u58 58) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3922,Z902,Z902⟩,Z1576,Z2390⟩,⟨⟨(R u65 Z408 65),Z3375,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1067 6),Z3999,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,Z2541⟩,⟨⟨Z554,Z3577,Z554,Z554⟩,⟨(R u121 Z1246 121),Z4079,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u71 Z2000 71),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z729 71),Z3780,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1451,Z2201,Z2839⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3247,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z935,Z3941,Z935,Z935⟩,(R u96 (R Z1638 u92 92) 96),Z2416⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u70 Z1103 70),Z4017,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1842 100),Z2579⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,⟨Z1281,(R Z4120 u60 60),Z1281,Z1281⟩,Z2051,(R u117 Z2745 117)⟩,⟨⟨(R u96 Z784 96),Z3830,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1481,(R u100 Z2258 100),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3882,Z845,Z845⟩,(R u96 Z1522 96),Z2320⟩,⟨⟨(R u71 Z309 71),Z3304,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z977,Z3965,Z977,Z977⟩,Z1701,Z2467⟩,⟨⟨Z496,Z3498,Z496,Z496⟩,⟨(R u71 Z1155 71),Z4042,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3710,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1334,Z4143,Z1334,Z1334⟩,(R u121 Z2106 121),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3101 u92 92) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3906,Z882,Z882⟩,(R u96 Z1562 96),(R u46 Z2343 46)⟩,⟨⟨(R u1 Z370 1),Z3328,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3983,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨Z525,Z3546,Z525,Z525⟩,⟨(R u96 Z1207 96),Z4062,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u7 Z1965 7),Z2675⟩,⟨⟨(R u7 Z700 7),Z3757,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1383,(R Z4165 u60 60),Z1383,Z1383⟩,(R (R Z2168 u110 110) u122 122),Z2813⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z911,Z3926,Z911,Z911⟩,(R u96 Z1616 96),Z2396⟩,⟨⟨Z421,Z3382,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4003,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1827 100),Z2547⟩,⟨⟨Z560,Z3583,Z560,Z560⟩,⟨(R u121 Z1255 121),Z4083,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z2005,Z2691⟩,⟨⟨Z739,Z3786,Z739,Z739⟩,Z1459,(R Z2219 u123 123),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3260 u123 123) u125 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z945,Z3945,Z945,Z945⟩,(R u1 Z1649 1),Z2421⟩,⟨⟨Z463,Z3427,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1848 100),(R Z2588 u122 122)⟩,⟨⟨(R Z604 u5 5),Z3639,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1293 u58 58),Z4124,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u57 Z2067 57),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3839,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2262,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2925 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3886,Z856,Z856⟩,Z1532,(R (R Z2327 u110 110) u125 125)⟩,⟨⟨(R u71 Z313 71),(R u96 Z3308 96),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z984,Z3971,Z984,Z984⟩,(R u100 Z1720 100),Z2478⟩,⟨⟨Z503,Z3508,Z503,Z503⟩,⟨Z1170,Z4047,Z1170,Z1170⟩,(R u6 Z1921 6),(R Z2642 u123 123)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3716,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨(R Z1346 u59 59),Z4147,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2117,(R u117 Z2788 117)⟩⟩,⟨⟨⟨Z88,(R u57 Z3106 57),Z88,Z88⟩,⟨Z892,Z3910,Z892,Z892⟩,(R u96 Z1566 96),(R u46 Z2351 46)⟩,⟨⟨(R u1 Z383 1),Z3337,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u117 Z1039 117),Z3987,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u100 Z1773 100),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z530,Z3564,Z530,Z530⟩,⟨(R u57 Z1223 57),Z4068,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1977 7),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z706 7),Z3761,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1401 u32 32) u60 60),Z2183,Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3231,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z921,Z3932,Z921,Z921⟩,(R u96 Z1627 96),Z2404⟩,⟨⟨Z433,Z3388,Z433,Z433⟩,⟨(R u70 Z1089 70),(R Z4009 u60 60),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1832 100),(R Z2562 u58 58)⟩,⟨⟨(R Z576 u92 92),Z3591,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u121 Z1261 121),Z4088,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z2033 u36 36),(R u117 Z2727 117)⟩,⟨⟨(R Z763 u32 32),Z3793,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1466,Z2250,Z2849⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3291,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z950,Z3949,Z950,Z950⟩,(R u1 Z1656 1),Z2427⟩,⟨⟨Z471,Z3436,Z471,Z471⟩,⟨(R u7 Z1126 7),Z4028,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,⟨Z1303,(R Z4129 u60 60),Z1303,Z1303⟩,(R u57 Z2076 57),Z2765⟩,⟨⟨(R u1 Z811 1),Z3861,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1508 96),(R u100 Z2266 100),Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3898,Z866,Z866⟩,Z1547,(R u46 Z2332 46)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3317,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z999 u92 92),Z3975,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1725,(R Z2484 u110 110)⟩,⟨⟨Z510,Z3515,Z510,Z510⟩,⟨(R Z1189 u32 32),Z4053,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1935 70),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3722,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1365,Z4152,Z1365,Z1365⟩,(R u46 Z2135 46),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3118 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3918,Z897,Z897⟩,Z1571,Z2385⟩,⟨⟨(R u65 Z399 65),Z3352,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u117 Z1048 117),Z3995,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1778 100),(R u121 Z2528 121)⟩,⟨⟨(R Z550 u44 44),Z3570,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1231 57),Z4073,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1993 71),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z721 71),Z3767,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1436,(R (R Z2193 u44 44) u59 59),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3236 u59 59) u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z928,Z3936,Z928,Z928⟩,(R u96 (R Z1634 u92 92) 96),Z2412⟩,⟨⟨Z448,Z3410,Z448,Z448⟩,⟨(R u70 Z1097 70),Z4013,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1837 100),(R Z2567 u58 58)⟩,⟨⟨Z580,Z3598,Z580,Z580⟩,⟨Z1271,Z4115,Z1271,Z1271⟩,(R u100 Z2043 100),(R u117 Z2736 117)⟩,⟨⟨Z772,Z3826,Z772,Z772⟩,(R Z1477 u125 125),(R u100 Z2254 100),Z2860⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3295,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z956,Z3957,Z956,Z956⟩,(R u65 Z1676 65),Z2432⟩,⟨⟨Z478,Z3445,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4032,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u117 Z1881 117),Z2601⟩,⟨⟨Z622,Z3670,Z622,Z622⟩,⟨(R (R Z1319 u92 92) u122 122),Z4133,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,(R u57 Z2083 57),Z2770⟩,⟨⟨(R u65 Z826 65),Z3874,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1512,Z2272,Z2898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2907,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3879,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1518 96),Z2302⟩,⟨⟨(R u71 Z302 71),(R u96 Z3300 96),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z974,Z3962,Z974,Z974⟩,Z1687,(R u46 Z2439 46)⟩,⟨⟨Z490,Z3486,Z490,Z490⟩,⟨(R u71 Z1150 71),Z4039,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u117 Z1890 117),(R Z2615 u59 59)⟩,⟨⟨(R Z632 u69 69),Z3706,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1328,Z4139,Z1328,Z1328⟩,(R u121 Z2100 121),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3095,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3903,Z876,Z876⟩,(R Z1555 u32 32),(R u46 Z2340 46)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3322,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1006,Z3980,Z1006,Z1006⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3531,Z521,Z521⟩,⟨(R u96 Z1200 96),Z4059,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1950 70),Z2660⟩,⟨⟨(R u7 Z694 7),Z3746,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1374 u123 123),(R Z4162 u60 60),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z2165 u110 110),Z2806⟩⟩,⟨⟨⟨Z141,(R (R (R Z3205 u110 110) u122 122) u125 125),Z141,Z141⟩,⟨Z903,Z3923,Z903,Z903⟩,Z1578,Z2392⟩,⟨⟨(R u65 Z409 65),Z3376,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),Z4000,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1789,Z2542⟩,⟨⟨Z555,Z3578,Z555,Z555⟩,⟨(R u121 Z1249 121),Z4080,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z2002 71),Z2688⟩,⟨⟨(R u71 Z730 71),Z3782,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1453,Z2211,Z2840⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z937,Z3942,Z937,Z937⟩,(R u96 (R Z1639 u92 92) 96),Z2418⟩,⟨⟨Z457,Z3422,Z457,Z457⟩,⟨Z1105,Z4018,Z1105,Z1105⟩,(R u100 Z1844 100),Z2580⟩,⟨⟨Z599,Z3632,Z599,Z599⟩,⟨Z1290,Z4121,Z1290,Z1290⟩,(R u100 Z2054 100),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z787,Z3833,Z787,Z787⟩,Z1486,Z2259,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2911,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3883,Z847,Z847⟩,(R u96 Z1523 96),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨(R u71 Z310 71),(R u96 Z3305 96),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z978,Z3966,Z978,Z978⟩,Z1710,Z2469⟩,⟨⟨Z498,Z3500,Z498,Z498⟩,⟨(R u71 Z1156 71),Z4044,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R Z2620 u59 59)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3712,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1339,(R Z4144 u60 60),Z1339,Z1339⟩,(R u121 Z2107 121),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3907,Z884,Z884⟩,(R u96 Z1563 96),(R u46 Z2345 46)⟩,⟨⟨(R u1 Z373 1),Z3331,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3984,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨Z526,Z3547,Z526,Z526⟩,⟨Z1212,Z4063,Z1212,Z1212⟩,(R u7 Z1967 7),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,(R Z4166 u60 60),Z1389,Z1389⟩,(R (R Z2169 u110 110) u122 122),Z2814⟩⟩,⟨⟨⟨Z188,(R (R Z3210 u110 110) u122 122),Z188,Z188⟩,⟨Z913,Z3927,Z913,Z913⟩,(R u96 Z1617 96),Z2398⟩,⟨⟨Z424,Z3384,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4004,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1828 100),Z2548⟩,⟨⟨Z566,Z3585,Z566,Z566⟩,⟨(R u121 Z1257 121),Z4084,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z2011,(R u100 Z2692 100)⟩,⟨⟨Z746,Z3787,Z746,Z746⟩,Z1460,(R Z2220 u123 123),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3261 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z947,Z3946,Z947,Z947⟩,(R u1 Z1650 1),Z2422⟩,⟨⟨Z466,Z3432,Z466,Z466⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1849 100),(R Z2589 u122 122)⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4125,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u57 Z2070 57),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3840,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1499,(R u100 Z2263 100),Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2926 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3895,Z858,Z858⟩,Z1534,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z3309 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z989,Z3972,Z989,Z989⟩,(R u100 Z1721 100),Z2479⟩,⟨⟨Z504,Z3509,Z504,Z504⟩,⟨Z1176,Z4048,Z1176,Z1176⟩,(R u46 (R u6 Z1923 6) 46),Z2643⟩,⟨⟨(R u70 Z661 70),Z3718,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1348 u59 59),Z4149,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u46 Z2122 46),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3911,Z894,Z894⟩,(R u96 Z1567 96),(R u46 Z2354 46)⟩,⟨⟨(R u1 Z386 1),Z3339,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1041,Z3988,Z1041,Z1041⟩,(R u100 Z1774 100),(R u121 Z2522 121)⟩,⟨⟨Z532,Z3566,Z532,Z532⟩,⟨(R u57 Z1225 57),Z4069,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1978 7),Z2680⟩,⟨⟨(R u71 Z714 71),Z3762,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2185,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3232 u59 59) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z924,(R Z3933 u60 60),Z924,Z924⟩,(R u96 Z1628 96),Z2409⟩,⟨⟨Z437,Z3390,Z437,Z437⟩,⟨(R u70 Z1091 70),(R Z4010 u60 60),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1833 100),(R Z2563 u58 58)⟩,⟨⟨(R Z577 u92 92),Z3593,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1263,Z4089,Z1263,Z1263⟩,(R Z2034 u36 36),(R u117 Z2729 117)⟩,⟨⟨(R u96 Z768 96),Z3816,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1468,(R u100 Z2251 100),Z2850⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3292,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,Z3950,Z951,Z951⟩,(R u65 Z1670 65),Z2429⟩,⟨⟨Z472,Z3437,Z472,Z472⟩,⟨(R u7 Z1127 7),(R Z4029 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1875 u5 5) u53 53),Z2594⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,⟨Z1312,Z4130,Z1312,Z1312⟩,(R u57 Z2078 57),Z2766⟩,⟨⟨Z814,Z3866,Z814,Z814⟩,(R u96 Z1509 96),(R u100 Z2267 100),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2942 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3899,Z868,Z868⟩,Z1549,(R u46 Z2333 46)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3318,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1001 u92 92),Z3976,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1727,(R Z2485 u110 110)⟩,⟨⟨Z512,Z3517,Z512,Z512⟩,⟨Z1193,Z4054,Z1193,Z1193⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨(R u70 Z673 70),Z3724,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1370 u92 92) u123 123),Z4154,(R (R Z1370 u92 92) u123 123),(R (R Z1370 u92 92) u123 123)⟩,(R (R Z2141 u44 44) u58 58),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3124 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3919,Z898,Z898⟩,Z1572,Z2387⟩,⟨⟨(R u65 Z402 65),Z3353,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1051 u69 69),Z3996,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1780 100),(R u121 Z2529 121)⟩,⟨⟨(R Z551 u44 44),Z3572,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1232 57),(R Z4074 u60 60),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1994 71),Z2684⟩,⟨⟨(R u71 Z723 71),Z3775,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1444,(R (R Z2194 u44 44) u59 59),(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3237 u59 59),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z929,Z3937,Z929,Z929⟩,(R u96 (R Z1635 u92 92) 96),Z2413⟩,⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u70 Z1099 70),Z4014,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1839 100),Z2568⟩,⟨⟨Z586,Z3602,Z586,Z586⟩,⟨Z1272,Z4116,Z1272,Z1272⟩,Z2045,(R u117 Z2738 117)⟩,⟨⟨(R u96 Z775 96),Z3827,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1478 u125 125),Z2255,Z2866⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3296,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z962,Z3958,Z962,Z962⟩,(R u65 Z1679 65),Z2433⟩,⟨⟨Z480,Z3446,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4033,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,Z2604⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨(R Z1320 u122 122),Z4134,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2086,Z2771⟩,⟨⟨(R u65 Z828 65),Z3875,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1513,Z2276,Z2899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
