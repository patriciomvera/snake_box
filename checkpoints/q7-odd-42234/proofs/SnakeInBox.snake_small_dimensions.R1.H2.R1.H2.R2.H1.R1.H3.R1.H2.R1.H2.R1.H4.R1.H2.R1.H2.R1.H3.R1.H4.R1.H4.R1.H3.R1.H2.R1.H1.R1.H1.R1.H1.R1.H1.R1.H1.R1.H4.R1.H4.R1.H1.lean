import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8523595838) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 109963377180726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 14832853195)) (node (node (lf 1433745) (lf 3178809) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 136354877866086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 1144036915530023070)) (node (node (lf 84022336846697872777953286) (lf 14228168788) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3959857203) (lf 8560262142083443753096) (lf 136904835915945)) (node (node (lf 4093911069) (lf 13422960712) (lf 4093911069) (lf 4093911069)) (lf 101717107974297) (lf 132505178595529) (lf 9298240007368016167084))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 126456320278586) (lf 30239321546787) (lf 30239321546787)) (lf 12819292319) (lf 68725718605853)) (node (node (lf 1450129) (lf 3162439) (lf 1450129) (lf 1450129)) (lf 3288703013) (lf 8412670172895966150788) (lf 7181459523)) (node (node (lf 1253401) (lf 16912523388) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 1679437) (lf 9150666052579047833768)) (node (node (lf 2214846487) (lf 16644186232) (lf 2214846487) (lf 2214846487)) (lf 16711622809) (lf 6174711876) (lf 132507192090799))) (node (node (node (lf 1368199) (lf 3211535) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 117661971955796) (lf 127005875314855) (lf 127005875314855)) (lf 1564857) (lf 1135028616763703500)) (node (node (lf 1220629) (lf 3195245) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 127007486189767) (lf 129757943210148)) (node (node (lf 101715094446217) (lf 13422362631) (lf 101715094446217) (lf 101715094446217)) (lf 34638307680295) (lf 15906513101) (lf 131407546245291)) (node (node (lf 12819095703) (lf 16107372568) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 6308945942) (lf 9372026984762365821102))) (node (node (node (lf 1417361) (lf 3211553) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 139652339056726) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 69825364451415)) (node (node (lf 99516339658901) (lf 1187845) (lf 99516339658901) (lf 99516339658901)) (lf 16040452267) (lf 43985364615176) (lf 128108608413863)) (node (node (lf 120407194837147) (lf 16643981319) (lf 120407194837147) (lf 120407194837147)) (lf 104465886920854) (lf 14027448519) (lf 13429788191944845393964)) (node (node (lf 3422871587) (lf 138549740404776) (lf 3422871587) (lf 3422871587)) (lf 11658900734477227884572) (lf 119311307448473) (lf 16712016057)))) (node (node (node (node (lf 548899) (lf 140203706269886) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 125356540198966) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705591) (lf 14967070875)) (node (node (lf 1695879) (lf 3178813) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 97926681115943859833552900) (lf 6308986960)) (node (node (lf 100615582834835) (lf 14630821978) (lf 100615582834835) (lf 100615582834835)) (lf 3691405347) (lf 12175256455500821782594) (lf 132506789388457)) (node (node (lf 6241624093) (lf 14362484822) (lf 6241624093) (lf 6241624093)) (lf 16711622839) (lf 1080978823360086160) (lf 69826438324327))) (node (node (node (lf 565253) (lf 3326211) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 138550948364346) (lf 56628540153895) (lf 56628540153895)) (lf 105015911309487) (lf 8389369933)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (lf 7315234853) (lf 56629748359235) (lf 59930162520133)) (node (node (lf 18143619751945) (lf 1105937) (lf 18143619751945) (lf 18143619751945)) (lf 270245118056103956) (lf 5436448837) (lf 61030211084363)) (node (node (lf 4228112411) (lf 17046839422) (lf 4228112411) (lf 4228112411)) (lf 34638710399019) (lf 50583239688212) (lf 140203907735759))) (node (node (node (lf 79790579942186610048679940) (lf 3326223) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 128657088397396) (lf 127005875364007) (lf 127005875364007)) (lf 12685025441) (lf 1135028616360984732)) (node (node (lf 46732801122323) (lf 3162479) (lf 46732801122323) (lf 46732801122323)) (lf 3154468903) (lf 127008023109831) (lf 1062977070777794724)) (node (node (lf 7969714099905612644488) (lf 14362001415) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 14967038151) (lf 16175194345))) (node (node (node (lf 1417373) (lf 3195173) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 16107913306) (lf 128104984289447) (lf 128104984289447)) (lf 1614019) (lf 69825364418639)) (node (node (lf 6641530511650192507012) (lf 10201636888) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8781505959783715651750) (lf 110514274869385) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 17046683655) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136309) (lf 14966972619) (lf 132507057873069)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 16980091067) (lf 977398781112287384) (lf 8389492828)))) (node (node (node (node (lf 1597573) (lf 2089201) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672799) (lf 1810525)) (node (node (lf 927837191354318982) (lf 3244351) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 16913399932) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 6174670880)) (node (node (lf 118209782161559) (lf 15436128358) (lf 118209782161559) (lf 118209782161559)) (lf 92484965266054652776169490) (lf 129206509478091) (lf 136905372803273)) (node (node (lf 14832345243) (lf 15302008932) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 1745043) (lf 69826438324271))) (node (node (node (lf 1613957) (lf 3227913) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 119860189937736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866527) (lf 105181121517887267174711324)) (node (node (lf 3422773267) (lf 3178833) (lf 3422773267) (lf 3422773267)) (lf 12684992683) (lf 56630687883331) (lf 59380406698052)) (node (node (lf 252219172996677640) (lf 11274616839) (lf 252219172996677640) (lf 252219172996677640)) (lf 846777897163456660) (lf 7315497029) (lf 59930564976683)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 34638576115755) (lf 14832803989) (lf 131407411994799))) (node (node (node (lf 7379382255801213173892) (lf 3277077) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707362447494) (lf 139652204838996) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1515681) (lf 8523604059)) (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 1646665) (lf 61029808136231)) (node (node (lf 7969822190145161560200) (lf 15301640199) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253416822489110) (lf 7449747535) (lf 68726792478821)) (node (node (lf 10805829789) (lf 116559507521576) (lf 10805829789) (lf 10805829789)) (lf 33539064504365) (lf 999917878962077846) (lf 16175177905))) (node (node (node (lf 647185) (lf 3309863) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 126459138850916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 122610245099679)) (node (node (lf 30238247673875) (lf 12080685108) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 128107132035269) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 11275477032) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 16040845519) (lf 139104127639757)) (node (node (lf 29139809902627) (lf 125356405981236) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 52233044189211) (lf 16980484317)))) (node (node (node (node (lf 1335443) (lf 139654890193136) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 116560715481146) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325103) (lf 6241869853)) (node (node (lf 401425) (lf 3178821) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 139654889193596) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 6715326495144419672198) (lf 1966213) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661834773) (lf 129207314800843) (lf 9150666052579048063176)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 136901614280873) (lf 1794243) (lf 13503584176538449985582))) (node (node (node (lf 319495) (lf 3260685) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 16107765832) (lf 100616656707747) (lf 100616656707747)) (lf 12819341497) (lf 139103053766861)) (node (node (lf 1220755) (lf 3318163) (lf 1220755) (lf 1220755)) (lf 15906218149) (lf 113812943986883) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 12214255623) (lf 119307280507029) (lf 119307280507029)) (lf 103366241058964) (lf 14832738507) (lf 495455339820105770)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 990910679573102740) (lf 140203773452463))) (node (node (node (lf 630813) (lf 3162395) (lf 630813) (lf 630813)) (node (lf 252227970163589156) (lf 128657222615126) (lf 252227970163589156) (lf 252227970163589156)) (lf 4765294659) (lf 6376054815)) (node (node (lf 99516071190675) (lf 57349) (lf 99516071190675) (lf 99516071190675)) (lf 12819243183) (lf 44535120437257) (lf 60480052314150)) (node (node (lf 50031738707987) (lf 15704342535) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 6375989319) (lf 68726792478765)) (node (node (lf 1335331) (lf 126455112319016) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 136903762043081) (lf 811059))) (node (node (node (lf 647199) (lf 3178801) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 47832447000599) (lf 12483338298) (lf 47832447000599) (lf 47832447000599)) (lf 16174686381) (lf 7969930299079227113608) (lf 136905372803303)) (node (node (lf 1946378261) (lf 12215001142) (lf 1946378261) (lf 1946378261)) (lf 11511025036863824265240) (lf 5436465225) (lf 132507057823917)) (node (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (lf 16980091061) (lf 50583642390554) (lf 2089087))))) (node (node (node (node (node (lf 286727) (lf 17114718431) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 116560447045686) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 14832853147)) (node (node (lf 1695889) (lf 3211577) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 138553901154406) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55531042086981) (lf 1144036915261587614)) (node (node (lf 84023517438318590189256710) (lf 14362001413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3557187619) (lf 1663051) (lf 128108608430249)) (node (node (lf 6241394717) (lf 14227767313) (lf 6241394717) (lf 6241394717)) (lf 136901614297269) (lf 132505178579145) (lf 9298240007368015970476))) (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 128655343566906) (lf 56627600613411) (lf 56627600613411)) (lf 17114325175) (lf 6241820749)) (node (node (lf 1712273) (lf 3211591) (lf 1712273) (lf 1712273)) (lf 4094042157) (lf 8412670172896167501956) (lf 7181459491)) (node (node (lf 18143619768341) (lf 17046683653) (lf 18143619768341) (lf 18143619768341)) (lf 270246767524986916) (lf 5167996997) (lf 9150666052578913616040)) (node (node (lf 4228128799) (lf 16912449553) (lf 4228128799) (lf 4228128799)) (lf 136901614182553) (lf 6174711828) (lf 140203907735783))) (node (node (node (lf 1630343) (lf 3244303) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 119860995244116) (lf 100617059360931) (lf 100617059360931)) (lf 1564849) (lf 995415378645057692)) (node (node (lf 29138736029715) (lf 3244397) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 119307280490633) (lf 13422878792) (lf 119307280490633) (lf 119307280490633)) (lf 34638307680279) (lf 14832738501) (lf 130307900137643)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 5839044630) (lf 9372026984762097385646))) (node (node (node (lf 1679505) (lf 3244321) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 125358956118106) (lf 101716168335525) (lf 101716168335525)) (lf 441393450110713923) (lf 52232909938719)) (node (node (lf 117108525703317) (lf 1089553) (lf 117108525703317) (lf 117108525703317)) (lf 12819226791) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 16644104312) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 14966989007) (lf 132507057873125)) (node (node (lf 6644129827) (lf 139649252048936) (lf 6644129827) (lf 6644129827)) (lf 12685107381) (lf 136903762026649) (lf 136904768684216)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114833137) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705583) (lf 122610245001371)) (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 112713432342723) (lf 6308986912)) (node (node (lf 118207768879251) (lf 15301640197) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 12175328513094859710530) (lf 136904835899593)) (node (node (lf 10805813403) (lf 14630469649) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 1761493) (lf 61030076833871))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 139650460008506) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 8389369885)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (lf 7315365933) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 252219172996694036) (lf 1187975) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524872212) (lf 6241787981) (lf 61030211084331)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 34638710399003) (lf 14564368581) (lf 140203907735727))) (node (node (node (lf 79791760533807327459983364) (lf 3178773) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 16107864148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1548465) (lf 1826911)) (node (node (lf 29139004497941) (lf 3211631) (lf 29139004497941) (lf 29139004497941)) (lf 4228243499) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 7969822190145161576596) (lf 14362402902) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913945622) (lf 1695823) (lf 129758144315562)) (node (node (lf 2214846489) (lf 100066832859176) (lf 2214846489) (lf 2214846489)) (lf 103366643761306) (lf 14967038103) (lf 16175194289))) (node (node (node (lf 1679517) (lf 3227941) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 136354072559706) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 7822122132367603810436) (lf 11274616837) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1450033) (lf 119311039013063) (lf 127558852591782)) (node (node (lf 120409073901723) (lf 17046757502) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 16040714443) (lf 139104127639781)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 1117012018962530456) (lf 8389492796)))) (node (node (node (node (lf 1204359) (lf 2072825) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 138550679928886) (lf 125906229469349) (lf 125906229469349)) (lf 11732412989545260630046) (lf 6241869909)) (node (node (lf 1187857) (lf 3277119) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 17047617662) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 6913040483)) (node (node (lf 100615985488019) (lf 15704342533) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 129206375243971) (lf 136905372803241)) (node (node (lf 10805813397) (lf 15435874321) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 1794263) (lf 69826438291535))) (node (node (node (lf 1105927) (lf 3178765) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551833775) (lf 121510733455565)) (node (node (lf 225194276496244755) (lf 3211601) (lf 225194276496244755) (lf 225194276496244755)) (lf 15906218155) (lf 56630687948871) (lf 59380406698020)) (node (node (lf 88520954929301) (lf 11275395112) (lf 88520954929301) (lf 88520954929301)) (lf 103366442524836) (lf 7315628109) (lf 61030076801099)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 14295802005) (lf 140203773485263))) (node (node (node (lf 7379454313395251101828) (lf 3211543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1450145) (lf 6376087583)) (node (node (lf 83417800140907063963435012) (lf 3252619) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 44535120453701) (lf 60480052543558)) (node (node (lf 1269787) (lf 15301927012) (lf 1269787) (lf 1269787)) (lf 105015777091751) (lf 5302214727) (lf 59930565189709)) (node (node (lf 10805829785) (lf 117659019165736) (lf 10805829785) (lf 10805829785)) (lf 33539064504349) (lf 119311441764553) (lf 132507057660081))) (node (node (node (lf 385031) (lf 3162411) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 128658162139236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 12214255621) (lf 47830433718291) (lf 47830433718291)) (lf 16174686383) (lf 128107668906181) (lf 136904835916005)) (node (node (lf 981886983818403986) (lf 12080021521) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119913) (lf 8781650092566125297862) (lf 139104127639725)) (node (node (lf 55528088969251) (lf 126455917625396) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 51683221266506) (lf 16980484285)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 117660227125306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325087) (lf 51133398294605)) (node (node (lf 663569) (lf 3195205) (lf 663569) (lf 663569)) (lf 1417261) (lf 125908377247941) (lf 7181492323)) (node (node (lf 7895918115861830975622) (lf 16643981317) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 29140480991253) (lf 129207314768067) (lf 9150666052579048063144)) (node (node (lf 14832607389) (lf 1966097) (lf 14832607389) (lf 14832607389)) (lf 136901614280857) (lf 1794195) (lf 132507192090855))) (node (node (node (lf 581639) (lf 3293453) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 136352864600136) (lf 127004935774371) (lf 127004935774371)) (lf 12819341489) (lf 139103053766813)) (node (node (lf 10403111059) (lf 3228003) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 118210990497987) (lf 130307766132901)) (node (node (lf 119307817394327) (lf 12214919222) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 15906480331) (lf 486447590205374506)) (node (node (lf 10671579287) (lf 125354526933016) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 1761367) (lf 9372026984762366017742))) (node (node (node (lf 630829) (lf 3195163) (lf 630829) (lf 630829)) (node (lf 252224121671548936) (lf 16107880534) (lf 252224121671548936) (lf 252224121671548936)) (lf 5033730115) (lf 8523604047)) (node (node (lf 117108257235091) (lf 1105925) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 43985364631620) (lf 495452590436827174)) (node (node (lf 10404224882845128286226) (lf 15704580202) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 7449731143) (lf 68726792429645)) (node (node (lf 2617548835) (lf 128654135607336) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 119311441666201) (lf 802866))) (node (node (node (lf 647215) (lf 3211569) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 139653278580836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042021443) (lf 1144036915530088654)) (node (node (lf 47830836371475) (lf 13422362629) (lf 47830836371475) (lf 47830836371475)) (lf 16174686377) (lf 8560226109437932765320) (lf 132506789404873)) (node (node (lf 4093878299) (lf 12482723857) (lf 4093878299) (lf 4093878299)) (lf 11511308765289750265880) (lf 5436448841) (lf 139104127590605)) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (lf 16980091053) (lf 51683154018330) (lf 69826438225983))))) (node (node (node (node (node (lf 286739) (lf 17114718399) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 117659958689846) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148527) (lf 121510733373595)) (node (node (lf 1302663) (lf 3277113) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 97926090784102505085681668) (lf 6376103969)) (node (node (lf 84023517546408279781031942) (lf 14362386518) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187603) (lf 58829979623499) (lf 136905372803301)) (node (node (lf 4093878293) (lf 14228267092) (lf 4093878293) (lf 4093878293)) (lf 12416639145) (lf 941365585509941392) (lf 9298240007367613317292))) (node (node (node (lf 172037) (lf 3260675) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 16107651130) (lf 30239724216359) (lf 30239724216359)) (lf 17114325167) (lf 8389369941)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 1630279) (lf 106993846205060452603936802)) (node (node (lf 13745439023113) (lf 17046741118) (lf 13745439023113) (lf 13745439023113)) (lf 270246767524986900) (lf 6241755211) (lf 1925227)) (node (node (lf 6375612447) (lf 16912621692) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 5704810516) (lf 132507192058063))) (node (node (node (lf 1122313) (lf 3260687) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 125358553464916) (lf 127005338427555) (lf 127005338427555)) (lf 1564833) (lf 1135028616763703452)) (node (node (lf 46730922074131) (lf 3309933) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 127007486173379) (lf 127558718357668)) (node (node (lf 119309428007061) (lf 14227767303) (lf 119309428007061) (lf 119309428007061)) (lf 30239992635415) (lf 15906480325) (lf 130857723322570)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 104466222637226) (lf 51682885550102) (lf 16175194349))) (node (node (node (lf 1286277) (lf 3277089) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 126458467762266) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 117110136316053) (lf 1187973) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 119310502125765) (lf 130857454854342)) (node (node (lf 120409073885339) (lf 16912449543) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813353) (lf 16040730831) (lf 139104396091627)) (node (node (lf 3615787041520735256611) (lf 100067638165556) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107373) (lf 136903761928345) (lf 2072701)))) (node (node (node (node (lf 1204357) (lf 2089213) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 128655075131446) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705567) (lf 14698504347)) (node (node (lf 1695903) (lf 3309885) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 51683221176352)) (node (node (lf 100615985504407) (lf 15301910628) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 12175328519692063703115) (lf 136904835899561)) (node (node (lf 10537361557) (lf 14630920282) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 1794261) (lf 61030076833839))) (node (node (node (lf 1220741) (lf 3178761) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 116561655005256) (lf 56628540137507) (lf 56628540137507)) (lf 140200551866551) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (lf 11879686315) (lf 56630151028807) (lf 55531981545509)) (node (node (lf 252215324504653832) (lf 10200743943) (lf 252215324504653832) (lf 252215324504653832)) (lf 103916265447589) (lf 7315529805) (lf 59930565173323)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 33539064487979) (lf 14564368533) (lf 140203773485287))) (node (node (node (lf 110512261243017) (lf 3195157) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1548449) (lf 6376087639)) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (lf 7449468971) (lf 8486466154191170060422) (lf 61029808365639)) (node (node (lf 7969822186296669536392) (lf 14630469639) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 252231819058266134) (lf 5436465223) (lf 130857655943338)) (node (node (lf 2214830105) (lf 102265856147496) (lf 2214830105) (lf 2214830105)) (lf 104466155389082) (lf 14430036119) (lf 16175177961))) (node (node (node (lf 1679533) (lf 3211559) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 138553095848026) (lf 128104984289445) (lf 128104984289445)) (lf 1630403) (lf 122610245099727)) (node (node (lf 7822230220957683957892) (lf 11275378728) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1369121227842879504) (lf 114912455614601) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 14966972615) (lf 130307900350669)) (node (node (lf 93469629776035) (lf 117659824472116) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 1117012018962432152) (lf 8389361724)))) (node (node (node (node (lf 1335431) (lf 2072817) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 139650191573046) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070832476190) (lf 6241869901)) (node (node (lf 139273) (lf 3309887) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 138555109113976) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 7181475939)) (node (node (lf 118209782145171) (lf 15704563818) (lf 118209782145171) (lf 118209782145171)) (lf 31339638579221) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 12684894365) (lf 15436226662) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 1761475) (lf 69826438291503))) (node (node (node (lf 73735) (lf 3195149) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 126457259802696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551833759) (lf 139103053766869)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 98530627489893313900199942) (lf 55531914428452)) (node (node (lf 84122774184073) (lf 12080021511) (lf 84122774184073) (lf 84122774184073)) (lf 103366442524820) (lf 14027432139) (lf 61030076801067)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 119311307415701) (lf 140203773485231))) (node (node (node (lf 237585) (lf 3227927) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 855787295642878112) (lf 6376054863)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702699) (lf 40136939708425) (lf 60480052543526)) (node (node (lf 50031738724379) (lf 15435874311) (lf 50031738724379) (lf 50031738724379)) (lf 101717107859607) (lf 6375989323) (lf 59930565189677)) (node (node (lf 10805813401) (lf 119858042454056) (lf 10805813401) (lf 10805813401)) (lf 68723570860085) (lf 136903762043093) (lf 16175145137))) (node (node (node (lf 647175) (lf 3195179) (lf 647175) (lf 647175)) (node (lf 8560081976655523119240) (lf 16107995236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 30238650343447) (lf 12214902838) (lf 30238650343447) (lf 30238650343447)) (lf 11879686313) (lf 128106595131529) (lf 128108608659657)) (node (node (lf 1286173) (lf 12080783412) (lf 1286173) (lf 1286173)) (lf 66524279119897) (lf 1712209) (lf 139104396091621)) (node (node (lf 55528894275619) (lf 128654940913716) (lf 55528894275619) (lf 55528894275619)) (lf 12685058221) (lf 51683221266458) (lf 16980353213)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 119859250413626) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325179) (lf 68725718605909)) (node (node (lf 1187977) (lf 3227973) (lf 1187977) (lf 1187977)) (lf 4094009387) (lf 7822338331541218279556) (lf 6913024067)) (node (node (lf 7896026202252887867526) (lf 16644087928) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33538930286629) (lf 981897982156300482) (lf 8855486620552901755048)) (node (node (lf 8117414157133615939732) (lf 1966225) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416524441) (lf 981902380739608722) (lf 140203907735787))) (node (node (node (lf 1122439) (lf 3326221) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 138551887888456) (lf 100617059377319) (lf 100617059377319)) (lf 12819341473) (lf 139103053717709)) (node (node (lf 1237139) (lf 3309923) (lf 1237139) (lf 1237139)) (lf 8707709976289488486564) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 88520954912905) (lf 12482723847) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 14027432133) (lf 495454789460115498)) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 52232641372183) (lf 9372026984762366017710))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589128) (lf 136353804124246) (lf 252227970163589128) (lf 252227970163589128)) (lf 6644342851) (lf 8523603999)) (node (node (lf 99516339626131) (lf 1089543) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 40136872591368) (lf 131407277777095)) (node (node (lf 10404368998033204142098) (lf 1966087) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 7449862223) (lf 68726792429613)) (node (node (lf 6644080675) (lf 16107503656) (lf 6644080675) (lf 6644080675)) (lf 68723570810909) (lf 136903762043033) (lf 2039929))) (node (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 128658296356966) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 1004422578034032798)) (node (node (lf 47832446984211) (lf 13422862408) (lf 47832446984211) (lf 47832446984211)) (lf 8855234388183685070992) (lf 8560262138234951729288) (lf 132506789404841)) (node (node (lf 6241361947) (lf 12483436602) (lf 6241361947) (lf 6241361947)) (lf 12416639157) (lf 12396576851988690042896) (lf 139104127590573)) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (lf 16980091037) (lf 122610379350219) (lf 8523726942))))) (node (node (node (node (node (lf 548883) (lf 17114587327) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 119858981978166) (lf 125905424130211) (lf 125905424130211)) (lf 34638576148511) (lf 14967070923)) (node (node (lf 1433735) (lf 3309881) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 16108044394) (lf 102815948431523) (lf 102815948431523)) (lf 97926681079912863791333380) (lf 6241787937)) (node (node (lf 87421443301523) (lf 14630469637) (lf 87421443301523) (lf 87421443301523)) (lf 3959873587) (lf 58829979607107) (lf 132506789388489)) (node (node (lf 6241361941) (lf 14362001425) (lf 6241361941) (lf 6241361941)) (lf 12416639129) (lf 1080978823360118928) (lf 1957999))) (node (node (node (lf 303109) (lf 3293443) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 136351925076026) (lf 56628003282983) (lf 56628003282983)) (lf 17114325151) (lf 6241820701)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 47833655337027) (lf 1876069)) (node (node (lf 18143619768329) (lf 1187847) (lf 18143619768329) (lf 18143619768329)) (lf 252230719546621972) (lf 7315497035) (lf 61030211084387)) (node (node (lf 2080595991) (lf 17046683665) (lf 2080595991) (lf 2080595991)) (lf 34638710399027) (lf 50583239688212) (lf 132507192058031))) (node (node (node (lf 40134926082057) (lf 3293455) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (lf 1548473) (lf 1135028616763637916)) (node (node (lf 46731190509587) (lf 3342701) (lf 46731190509587) (lf 46731190509587)) (lf 7449485359) (lf 127008023044291) (lf 129757741613220)) (node (node (lf 6789122479188201341064) (lf 14228185172) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307581975) (lf 15906611405) (lf 130857723322538)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637210) (lf 14564384919) (lf 132507192107217))) (node (node (node (lf 1679493) (lf 3293473) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 128657491050586) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 117110136348821) (lf 10200743941) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 128106595147973) (lf 130857454854310)) (node (node (lf 102815008776339) (lf 16912539772) (lf 102815008776339) (lf 102815008776339)) (lf 31339772813337) (lf 13893198023) (lf 132507057873101)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (lf 12685107357) (lf 1117012018962530504) (lf 68726792364093)))) (node (node (node (node (lf 1335429) (lf 2089209) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 16107618358) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672815) (lf 999920078253801626)) (node (node (lf 1695919) (lf 3211583) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 16644964472) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 6308888608)) (node (node (lf 118208171548823) (lf 15435874309) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 12684861595) (lf 15301640209) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 1745091) (lf 69826438324303))) (node (node (node (lf 1351813) (lf 3211529) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 117661166649416) (lf 56628540203047) (lf 56628540203047)) (lf 140200551866543) (lf 68725718556701)) (node (node (lf 3422740499) (lf 3342667) (lf 3422740499) (lf 3422740499)) (lf 11611234469) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 252219172996694024) (lf 10201653272) (lf 252219172996694024) (lf 252219172996694024)) (lf 103915996881045) (lf 6241755205) (lf 59930565173291)) (node (node (lf 6375596055) (lf 100065759117336) (lf 6375596055) (lf 6375596055)) (lf 33539064487963) (lf 14832804037) (lf 131407411994831))) (node (node (node (lf 6198790635083801870468) (lf 3227925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 138552693194836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1515697) (lf 6376087631)) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 8486466157489704943750) (lf 61029808365607)) (node (node (lf 7969822190145161576584) (lf 14630838362) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913847318) (lf 6376005711) (lf 1941613)) (node (node (lf 10625473221738958618640) (lf 109962437656616) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 122609976533143) (lf 16175177937))) (node (node (node (lf 918828892453732484) (lf 3227943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447385737) (lf 139652607492186) (lf 128104447385737) (lf 128104447385737)) (lf 1663171) (lf 140202699612375)) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 128107668906183) (lf 130857387475110)) (node (node (lf 837756402579759250) (lf 11274616849) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 16040714439) (lf 130307900350637)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 1794139) (lf 68726725247036)))) (node (node (node (node (lf 1597575) (lf 2040049) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 109963645616186) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325111) (lf 8389369947)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 118209782210711) (lf 1966085) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834789) (lf 129206509461699) (lf 136904835670185)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 101716973658265) (lf 1761427) (lf 13503516619794991923246))) (node (node (node (lf 188423) (lf 3244301) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 128656283091016) (lf 96218610196643) (lf 96218610196643)) (lf 9371806279240076607646) (lf 121510733455517)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 98531217785703672605851654) (lf 59380406452260)) (node (node (lf 101715094462613) (lf 12080701492) (lf 101715094462613) (lf 101715094462613)) (lf 101167217803412) (lf 13758980293) (lf 495455339820105802)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 121510330671253) (lf 140203773452495))) (node (node (node (lf 368669) (lf 3277079) (lf 368669) (lf 368669)) (node (lf 2066251531580122365960) (lf 126458199326806) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1597507) (lf 8523604055)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 11879702695) (lf 44535120453641) (lf 56631426072614)) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 7449731147) (lf 68726792478797)) (node (node (lf 725166411895472272) (lf 125355600674856) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723570860077) (lf 119311441764505) (lf 8892402629997261095088))) (node (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 140202699579599)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 132503030833321) (lf 8560262142083443769540) (lf 128108608659625)) (node (node (lf 2214830107) (lf 12214255633) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 5436465229) (lf 132507057823949)) (node (node (lf 29140078370853) (lf 16107601972) (lf 29140078370853) (lf 29140078370853)) (lf 12685058205) (lf 423388948615217178) (lf 139104060407996)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 12819292335) (lf 68725718605901)) (node (node (lf 1319057) (lf 3342661) (lf 1319057) (lf 1319057)) (lf 7315234859) (lf 8412670170696942895236) (lf 6913024035)) (node (node (lf 7896026205551422750854) (lf 16912449541) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538930286613) (lf 1053955576194228418) (lf 9150634525732254580904)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 16711622825) (lf 1744981) (lf 132507192090831))) (node (node (node (lf 1237127) (lf 3162383) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 139651399532616) (lf 127005338443943) (lf 127005338443943)) (lf 1564861) (lf 139103053717661)) (node (node (lf 1269907) (lf 3178861) (lf 1269907) (lf 1269907)) (lf 1433647) (lf 118211393167559) (lf 129757943210180)) (node (node (lf 119307817394325) (lf 12483354682) (lf 119307817394325) (lf 119307817394325)) (lf 34638441930791) (lf 14832771277) (lf 131407546245323)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 6308945990) (lf 8855513644349823500462))) (node (node (node (lf 1286289) (lf 3178785) (lf 1286289) (lf 1286289)) (node (lf 252227970163572744) (lf 138552827412566) (lf 252227970163572744) (lf 252227970163572744)) (lf 5033746499) (lf 52232909938767)) (node (node (lf 117110136283283) (lf 1106053) (lf 117110136283283) (lf 117110136283283)) (lf 12819226795) (lf 43985364631560) (lf 131407277777063)) (node (node (lf 102815008792731) (lf 1966215) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 14027448523) (lf 13429720636300764741676)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 11658617006051033448476) (lf 136903762026697) (lf 16712016089))) (node (node (node (lf 1302673) (lf 3195187) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 16108011622) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 1144036915530088606)) (node (node (lf 47832447049751) (lf 14227767301) (lf 47832447049751) (lf 47832447049751)) (lf 3691421747) (lf 8560262142083443769480) (lf 136904835915977)) (node (node (lf 2214830101) (lf 13422362641) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 114912858317001) (lf 9298240007368016167116)) (node (node (lf 88253503491431971867082756) (lf 102266795671606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 122610379350171) (lf 8523726910))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x311e051809d094a12bc6234c79879e1fba63bcc6100be018c63b4b79814602843cd8b7898ef16343244c458806311263ac1810d1531ce34d8789184d31be637898898e31f7440c4c6f8b263182636c21f176931ae24085a898d30e7422a4c6788061ffa632c0bb078d3186630899c98c707ec1934c61902a017c031864698bf028c050874f0ea21f5c3cd899898bb08ec3734c5b808e096a62cc40306b1315e37986e698ab19443fe4c538dea2dda628c2130dee1b122cec019003a1672627c6f70d7d0d1e1a386d89087210c03e4c4d895e170a625c6f10d7d312603e8845119a21940e74c4789f22602622c0ef0695310e1ea87ec9883115461fc3cf0fd930f63498bea987703940a84c39882e25f261bc3890fc530d61c7814e98670bfc1914c3182a617d2617c1fb15dd2bfe57f807c985b17643f14c2b819e0c9a614c693184f08a436a4c25813e02740888387029d308e06085a6984307ec1954c1f83f62c2a60ec14f01de170260dc0f90b8130663c387d6982f072c3474c15848e1bba609c2470dd5304634a86b2981f1e243694c0d8cae1ff2605c6250b45302640b899c980f03e4183834a980b0e0c1994c03895e1b5a600c0a1013a09041384bff87d225f25fec7890da92fee23f86b097f30c3c3ed4bf78ea22fd631287e897e70fe419c4bf18b1626225f7c74f0fed2fb63a887ea97d708a436b4be9818216925f3c6950ea6120c3584be586161f6a5f1c3070fb52f863c386e497bf20544d2481f91ae207a5e6c36317992b06560807c97bb0f3c22a4bdb894a170a5ecc0f90b852f361a682ff17992f5e18287da97ab1cf439c85270a112f4e40889a897a3032c1924bcf819e16925e6c39112e92f2e419805c979320344d44bc7819e168a5e2c4810d6120763ff84030789206e40e881a978712bc2df4bc1819e0c925dfc07d0f2e211c45c88ce915323544544bbd88ce14dc250435583ce0d5419b4bbb870a090413c4b1f87fa2c7a5dcc5410a7a1afa5dbc7a7048a1b9a5dac38506b12e7e2648b9e9767150c24e4bb18a8612825d7c04702612b1631d8ac4975b0fe419a4bab89821b925d4c205174f08dc13b4ba584720d725d1c4c50dde1e1c3ff4ba1897e17425cfc7a50dc92e763a786be9737091c1ae4b998c9a1a2a5cbc40916a12dd6489875112152d6e10f835c96a717743f14b2381de2d4c48d8b5b01f223cc591837511de2ca42018b74971701f42098845119a224a593c2130e121b02591cb5b01f223cc0778b231246108c013802306b60d841c2821f164d2c8e5c58b2311dd2e5634d8b93895e1b4a591cb0911ee2db420b838506c223ac10f8b2296bf153c5af4b5b92062d6c5c8c91f102a245a59fc029004a2cfa5c3c3e306652dfe1c882fb08a920ae03e882b10912d4e5bf80f911e603bc5a98b86971f0f541db4b5386c6009c0128b5311de204c5b6891f11ee0c041ea832896a72d0c201880f16a52e1e5bf80f901de2e1a5c6c64d0be92e2e5948b8988062d425c3c8f31026203c1c4891f12462db432b88f717122e1c4774b89804e2bd25c3c80f12462e165948b83880620025c0c7930ff92dfe4818813123e2d6e014802516b52df61c187e296f71ddc0374b798ec61f5a5bbc4990d7d2dd65a8892316e7108c5944b718d261b5a5b7cb3511fd2db620b835a96d709043734b69885a0f1a5b3c4c30dc92d963ca87fe96c70b8c0484b618cb61a3c5afc5510ff92d761b7813096b7162c59f88fe96b3009401181308db71e2436d485991aa216258cc71716312d5e400855d0ffd216e46b885a96ab0fa41e34b5392462d4632b8800969f1ff41698412969b111c1e34b4b8b7e156c3fe4b498cc220025a3c3ef078d2d1634d86d496870e0c1ad4b418efa01ba59fc6250b512cf60f38b3b887e0cca59cc24106b92cde11c8aa2966b00a401285a496671bcc3f14b31804e0094597c2ff064d2cb620e8ab0965719444004b2986fa0d6a593c25b11d52c96211835a9647009c011825a96430bec13c4b1f87f601ba58ec37f06b92c6e4858b11121d2c661cc87e2962f0e4458ac3e316252c463498b109627084c1994b118052009c35a4b0f8c2e1fb2586c4ad0da52c2e34986b490df234c4374b0986022c1e0138025064d2c1625985bf0aba1b4a581c4c30dd52c06013802304bd2bfe4218afd91a6229257dc69b0fb5197e32f84b30b7d2bde014802315ed2be61c1835c95ef13742a684e095eb0c041ea832295e71a743ed4af189021ad2577c6930d652bb61fa806e95d71b1436085450ef201ba574c6c50d82151424e4adf8ade2b7a573c7b90ade0242572c2930e992b8e3cd874c95c31a543a8873695bf0b9c0484add8d2a1cf256dc28d07992b6623885a095af03fc07e8aac95ab03042d14ad383de1b1a568c0c1064d2b3e07c834a959b12042d04acb84520d22564c6c70d7e1c3410b4abb801607f455d4ac78b36166400f4ac58c7201ba561c7470e9a0aec29d806e95832104410c05d104220d240dc81b00152afe28d874a957b002c55dc05d103623544194ab9907e23544584ab7894a16fa55ac82b11692ace3b9877100dd2ac61f183c6955f10243ff4aad845a08bc555c00b00fa207c46b88409553210403e4aa788ce1d12552c38b029d2a8e2ca8597003d2a8611d86ea953f09043754a9d840a0cda54dc2130d89) (ReplayFast.packedGroup 6 0x1fec31487e709120d2c19281250091122626f84e108b21222684c75b0eba0172683c62b1a0b0f743f64d038fd61fa41ee83db0c520172680c2d305a20d2267fc411196f19744004cb185f6251c4c2890107c62dfc58a8a4519921d3c3a88a49078a32dc14582930522074c0488cb10e89332666487e899fb0bfc1b48cfb87ba1fb467cc187064933de0f483c49077017445c883a99eb19842df4cf38e9e1b1a678c617148532ae17f80f9195533be32b85be998f19446634ceb8c521fa2673c70d0fc5207e3498a448683207c0054045958e280c022839113d60bfc1ce89b506c633ac522870f19ce03e41a6834b19662944606821f0f0e0d02673c045089e111c6758a450e1e29046778cb319ce2942677c787196629445258cef0f0e251c4c289010f1229243b1874705161f5c14885830b0201bc048815f078d33ae0228363158e280c1c889eb05fe0e744da8ceb19e203e41a6834b19e632cc6068a5099e7087c07c878719e629441a0c7fb0b8a1294368834099e720243258c1a99e333ac0228ac714060e444f582ff1482292c4088a5119ce1e1c6728cee913b234c44e4cef96ce291a676c2c505860d22675c703148e01145638a03072227ac674c2ff19c9339e62a8cc699cb1a4c3ed4ce3879e0f12670c3cf01820c9266fc8d71135337625285c499b707a410d4ccb809a051a022cccb008933660f583c4998712943724cab86ce0d32424c04d0bca053a376c6170fd10d063768a46808b2b1c5018045198621241e783e3089a27ac17f8ca7149a32ac191834103de087c13d834d009a2ad607c89b490932b1c501804509a2260c4a28455039232cc5288a4b102a293c606865716c2325c5a882d30d1e1a2c03e862910922ad42be4cd78bca1f8a66ac2af0789334e3d6880895471e1c4044045928e24045208045148e130c3818aa11545334610f834c99970bec52546c3892e1b0a022c0451482292c17d8cca999f1944666c7890ff9332e5258815149e261465b83cf0fda332630b8cc78b26290a55cc57d157201f2661c7151495330614983c4996f0f1c65f8454808b011452085db009a053c56386cb128e114c2268a4b0e2a09e413d81e704a60b741e24ad18e2e1f8a022ca4115a20112632c1ef06452b463878ac714062c544f582ff01de2b444da8367069a087c1a0894718c92b4658a89eb0e1e176c02687e3149a0da417f834d043e09e413b845303de2b440a84c6598ca04640dd83c686830f3c2258cc6808b2b1c5018a45198229346598a510d2603bc4a389851202330c4da836f14960bec38a8341039206d422681d7025e04640348193008a006419a821b04f50d0638a82fb158e280c65b84550f0e0f3c1f186d50ffe27ac10f8341198f0c8c0f78272998b0d043ed4cc3948a1a4c52089471202176c026810b14960bec38a827b04f207bc0f3801f097613f423886b499832cdc5204cbf8366062c0eb4cbd8aea13e265dc3cf0fd52b1e5638cb9994e293259bc71718592b1e5638a41070a0d644a38901166d32d63c386d8958f2b1c5288cb39022292a563c38506b209045238b6d01de2b1c6268a2c958f24044c28947070a2db41ac823d04722b1c3c38241148e292c3c48a4905f632cc4f585bb0fba03bc38a8cb5136a17ac1ba86570b8a129465b81c9025e1a3c022857509fd32de4c2890108aa20541e783e707ca293c3f5806f0e9e160c3eb4cb58e2a0e145b68359047a08e417d8cb302120134645801f04f6024425c8cad0b0213ec145848f043532ce1f18ab108aa0f140dd818b05160244658806f0ece1d12563c38506b208e44a389010ffa19845638a429963144428b806f003e0f9c0b183c6995f125c35f4cad879a0f140c78ac299570d8c1b489eb19530f8c22a4b7b8e9e1d1a3c0c77916f51dfe3bf806d0f01228646a88a0994f205c5254ca584820d62651c30708120eda650c24706c1327e26086ea993b12bc2e24c9b90722334432883311aa20fc40087fd05a6104403e8b610ab6073c64cc0f90b8931d63158c750fd9325e208866b1001325626585610ade1f5a649c2e1052d324631f863d00dd323e223843f06b1323619b8333032e03aa645c421021a0d6a574cae900621b12644c2070d812d8e0208b6299070c0417f89fe98ef1a4c34a8a7c98df235441f451f88ce147a464c8c91339318620e8808919323245e94bc98df6317a464c863134a2644637809311c2184432b87ed0fd21a243458c0d16a2060415587510eb62d7c169805d0f2e20cc452c8d51191218e4c88c8318ee31846378635130a16ec051809d0c2216844318471090217ac4c084f9094a22942df486398de318431a89850c221684240847b0b46218c452c6571791218e0908927012616fc2e086890d1615340d0817f096e22944698863039d320e6378c610c6a26142dd8c771322249c04988e10c221a4c64185eb024232242d0847b0b461b4c58286d70b8616fc1688ad7014e1964080c07d02022114466885699131294630863518ee31bc2dd86111906179c2f586cb130a028c04f809d101a26a432b85a10b8211c407784fb0b4603040a3839d102a1c6a643c3010645320e4c88c831309321607785c299071b2c2dd80a3013a24ac04185a108e212044c084f90b32133a640c42d06c131fe24084da98ef204c63b4c7d8ea21fa263dc21f0dad)) (q (ReplayFast.packedGroup 6 0x1ac268eca870ea229d268dc4091001346653d89e3150a30f450a4d178ae21f0c68ac08b0d0519fe017802d066d19ee33f808d0cf5344e04480850d0534463e487cd0e89343e0e1811a80a702740294b55937203e4503493b92762d543f44cdb822a0d6a5aac7eb07aa185c4f7496b8c2e22e24b3c04300821bba4b1c74512861e124afc1eb06b1256e3a386c7127f07a449f495783f62bd24a9c337066a0adc10c493b92761fa24a7c5df12971bfc3f149478e161f8a4a1c74505661d3249fc2af042d24ee30b8a1c926f07e4577401f9232007a499c905127524be4808936925723d44994921924224ba494c91d12552426492892891b7245446d48d791fa235a46ac8f111a9234e47488d2919b244446648c1921a230245ec8ed117922ee47c88ba9173242445c48e5882e2d52048c8e5012122ae47288aa912f238c44b403d805600f2019c8dd006521fe010887e91bf00bc66d40538056014a027c02b009d01460158050809702540254049812a0122025c0350095012601a80488123237c0484017802e024200ac0150121004e0098090803f257c00f493b9296007a49bc947003d24ce49d801e925f259c00f492b92c6007a494c96b003d236e4ad801e91af250c00f48d5926e007a469c92f003d23364ab801e9183254c00f48bd9266007a45dc93f003d22e64a7801e915724ac00f48979252007a043c087003d0216042801e8087010c00f40418082007a01ec03d003d00ce019801e90ff236c00f40898112007a01fc03f003d017644b805c8017225c005407d917201f2413c8b9104d219e45c88669073233441c4829919a20a2412c8cd10491a9646986a49047234c411486b91a621aa42ac8d310a9213e469884e9063234c418431191ae0c4243ac8d7118121ce46b88aa90d3235c43a484d91ae21a2423c8d71099211646a88728d4b22ec352483d917a1a92188c87f062101f6423807c9073211403e405d907a017241bc83700b920a641c805c801720a40054827904e002a412c8250015208e411800a95af00dc56b4aad80722ab264ac04319291b6e34d86da993f1bd464f484987462122686c38719152cc61b48b3095cf010c5734103806e040a176c09905d9073e04b81ce81ab009406a41ff804e07fa100c0270401041601b8104846700e41194231807208c211ac039046912d601d84b4896f00ec25b44878052121a242c0290909012e011804a8093008c024457d813615f2069c02501a5342e3858c2c99b70abc66d4d09872a2e1a5bcc6f116f12ece0188bb2976300c45d8458981461622267c043099d132e02184ca899b010c266449f8062127a029c03d00a5161605185848b0f028c2c340e9805a03a2075c02d01d503b601680ec85fb028417e404f807a013a028c03d00a1075e04f81d695bf010c56f4119807e046208dc03f0235047601f811c84a30104128424b8082092a08fc03f023d1276018849c843b00bc10e424f8082093a129c04104a50936020824c894300c425044a38062128a10dc02f043508660178218842f00bc10b4cbf813e32fa28fc5370a3d2ef60188bbc9a0701340a74cd189921bba664c5190e89331e28c87af0e8932c660d89b4808b011420e8a5108062d444008cc71481326e145874a98df103c3ff4c41809a0542420c2110d8120d6683878f00fa210446b88351a061d643ab805c962b1db43a285370d7d2b1e0df83c69137030c095483f8ece1da4037483385160f12368cc6f00f91226288874482530acc14b4045958e280c6538a4d008a28b452582fb102220545288a4f11360d8c1ce8391136a27ac4198d0705fe33fc12a898311fe251424487ff0ffa103c32d807d1082235c41a88691a1233243f683db00ba14b4298869109c2049c094834d064e076c100448985fe33fc52584890da2196c2a8855b0d12137c3f3812906491b4617f8d010f0e1d3c6838a4b130623fc4a2807d1082211c46b88b9106a233c6848cc9148a1fb438483db0fae01742ba85310eae1a2426d87970ff61b441a4483399fe260c47f89451a0620cc46a883f162a1ffc3fe840f0cb601f258ac8ff1306340c41988d5107e1fa417f8cff128a1e1c2448d010d0e01f43c9855b148e137c37e812719a21b9a44dcac71406329c5268a4b102a293c0228a2d1022294417d898311fe251444d8a41181a195c63a8c9b162a27ac17f83690912340c0e48cc918812c56525881114a22b1c5018815149e0114516889b14822d442078983128a195c63a8c9b181a33fc47f83e316fe2c540e48a4516c21a3c684807d0af61fac423805d11720a9c4678aef0d661a543cb489b958e280c6538a4d149620445288815149e33fc17d898311fe251444d87ff0ffa103c32d807d1082235c41a8cb113d60bfc1b48d071a0633243f683db00ba0f3c296845503921a42664c6290fce017415483229963251c4c283e316fe2c546588ab1078a291417081b319921d44048879f1491226e5638a03194e2934525881114a220545278045145a33fc17d898311fe25143c38cb113d60bfc1b48d011a0e12240e48455079e1fac3f68325064618a434382a900ba20cc41c88d5119a20fc432807d039e156c09484de8913341c17f83691a021e1c67f8255130623fc4a28b6100fa210441f88d711aa20d444d882d1a061d3c6848a450e121f5c2ba868f0d22) (q (ReplayFast.packedGroup 6 0x10342058aa89c4b2d7c2ad84de9c471d7449b4d83860e360a710c801081610343f687e90d12370c1eb852d1581387e29a85849c3b25d40098017002a23526cacdc30da2226c42f852d1b2933c63128cf09a97352c62145f187aa0c0462183b70be220026accd6f1b861a2c368817f1ab1386e1c38d889bef262c4a689071bed38666f18a431c2f185c6214e15834e02b40ae4e138af212ac26f4e11835a068c0974e0f836219545544e0d802a22f26e9c301190e0ed43ff82a91ba5382e00a89289c132cc44794d878bde361c40086571b1e162c4814e078cae37fa6b9cd7301a937ce4c188ff0bde29341b98d8f86020f546218d07076e2004314865d1be523163148d8e908b16344e84105926223ac4b7840b081a0c041ea8e071886341c3f58c87064a18a415480c3020a20a45e5883b0ffa217442288c5106a05743af83bb03ea0a02703c93111d625bc1ea8c431a0e1fac64386290552226a702c0a70b81226e410889b1551380e3c48a809c03218455481cf16b315e4347489b8cb6370c5af86291ace1a3a42bc72f0501008e0128023164604b2082c40b08121034180865b0cae1a1441c8aa916b2217442b8821053e0eec0ae8105113537fe2c98a409bfb04440a64df18cae162c52e40038006361e2c6898289c313844bf400386022c1c6f88c430c520f543f58d07081610342f783011bfa00dc00180351b0e37cc097883b07761a1443b87fd0e560a026fec5ef1bef310c3148d070816103418083d5190e361c6f981f1104220ec1dd8aa910ee196c14088350ff937c66f88df69beb102c2068df49be30c0432b8dfb160e37c26fdc03b006e17126f8cc430c52341c32b840b081a37c46c388209bf302b42e04df7988618a4683840b081a164c48189491beb361c4108aa90cb637c26f9c3011b0e0c9441480a910ba05726f8c86115522d7c0e7868e9bdf068c3454ded8e6a0a026f5c0d10b452d2e3348b4a9bd3156c2df4de78cd22e026f2c59314b9378e3128c429b87196c6e144778da211dc55440c78da22aa46d285a30b42120c23d8bcb018e0d026f0c48109b9377e37d8b669bbb1b445548da50b4603340628477979611dc1a04ddb8d321a5c1a04dd98cae1702082c0ad0209375e0f582949b97361c6de81f11b9e372c206840b0ff615ea6e4c59313a5371612384c91b75355624085a48af737140e78d5484af0c0419380cf0192361c6de8b070ffe200432e865b1baa37243688aa9105a217c43c8bcb10b636940e7815d0d220ef42bd81df00960bb412b4dd5858e0b4412c4dd3859a2b0241ec7db0b4a117441e4dcf9002196c32e87ff1b7a07c401383011b9e07dc0f881fb004e0c043118da510762aa43ed87910f2a0b3441e845d076a0c842d24dcf9b8e373c2d08dd188ba1f6a6e7c82510462174421815d059a0ef26e6c6d115522f2c6d284830b51372e6de87fd0ffe197432d840b1b931b444218aa91796369423b88231b8f03242d1447788ee168242ac34b1a0221540814dc590be21843688da51b872d7c3444dc189021ada6dfc2890e8d36f618083d301a20c926ddc017002601026dcc58b149d36de023825c9b6b163452745278e72149c39e4db38ec636b26d8c76f0d8d36be02384e09b5b1bc43604d9d83f61a4c61787951b3936ae3a784710d6d22de0fd86b68c63247c4d1868b0d1e14ac02e88b70c6136a634e869f1555369e3cd86e49b4b189c31188209b470dcc6c3c3011b0d36863098bc69b3f188c6c74d9d8d6a2aa429888209b371d8402e88c69b33264c4aa8ac089a7134c3444d978d421f6a6cac1cf0d21364e11382231555364630a8d8f8af61a226c6c6c50d7e0ae410b4d8b977216126c4c11106b5361e1e881f70645361612f825d03b608d26c1c409069536062b784ca9aff306c5074d7d8de61b92399c0e30b711a961b98b091002102c20687fd0b7e17046b7803b08c21b342ad83ab108607c439986a49ae315842c2473390461ccc6b84d7b881a102c5604d7981aa20944284d7781de0d6a6bac159157935ce4278836875706b46b7803b08161ff42ad88390da221444328d730bea1a2c0aa83aa9ae70c0430c861517960f441948c87014e0dc406a43ab8756073c1b88c869ae302b42fd4aff8076102c3fe855b15fe12da6b7c09b012e1a3a6b6ca550c9a298a4c6c98d002e004c00a88b88017121c005889e9ad311842a685a30b42032426985291ad135ae18087da9aaf355c0ad4d69890e2264450881b0d3e12da42ac8551085359e0e7882910c9154e01d85531acb12dc00588a69ac7188c6b0c4830b41357e4f7864d13d93576521864d1481356e30985a29ab3217c0e741778c261a243458b5f107221940e781770be9355e42d8aa89aab1a2c5b086231581354e6a9836d06e627926a9c9c906d2272a6a7cd4f1aa3194432b8a529a9f29843268a6e9a9b0c1c1a44d4b8c2e29aa6a4c6770cf2005a6a3c5630ada13fa656c2931959351607383f70669350e6a189cb06ee26ba6a1c36f06da26aa6a0ca0d0ea2282269fc1bf02e134f61bb804704bd34ee30b8a6e9a731e040378d3789361b1a69ac2e105ca07b2699c2450ddd34c6149883f0e8d34be41f87449a5b1bec3724bfd8d362ff2695c61714cd34966928d29951a1d4453d4d279a36283a692ca8d1a3e29ea691cc771a431d443584d1f8d2a) (ReplayFast.packedGroup 6 0x204400f4ef9889609c277bc41d1deb0fa41e24ef3805a00bc5f94ef18cfe23c2777c3e307893bb616d82fc996f103465b452b8a5214ac2d04eeb831206142d14ee9847e0bbc1744ee787aa1faa772c23d083e0d7a771c8211dc32aa476fc40f1a021ffa76ec51901213b6e14887469db33b543f446ad8d5a169276bc79b1bbd3b563ed86a90b413b4e2be81cd0d213b3e015802f1d9d3b460fd86b29d9f0bec13d4ecd8d2e1a6440d4ecb901a2492764c011001e003437c8713119a3b1e60f88bc9bfb00b40158dfc9d8b13f442285009d8708a445e4ec18dfe132a75fc0d11d7b120c23d8abc9d7700b401581d3021a051a608c1fd182135963ed85c30b820c1418184590ab2359275cc76f0eda01ba75bc2290d3a0d3407e88229d6b0e6c759c0e506693ac61e783389d5f11b42b084ce9d5b12c42598aaa9d570ffc200806e9d5311942674ea7878e0ac41e6427f8592077c13f4ea584261b02751c6b31d431f641914e9f885a0f1274ec52309093a6e109876f0eda0ccc19b819700dd2aee0fa8aba9d330f6c74bc75d0fd53a5634c83030fb53a4e1c183589d1f00ec7474e918b26262a747c8211d0d2ab63ed834b06921a7407880f515593a3630e85a29d170e4c5c34e898cee1edc4044e878ab206c45544e8586960b3c1a64e8381860c141924aed9a8a2bb2740c6bb0d7a152273fc015002e00fa73ec665170139ee3cd86e69cf300b401885b89cef126c62544e1813602542704e7585da3612739c2ed04b1080625b85c283bb07741004e71819e04b2737c3b50e561ffa736ce67155139ae2358567099539a6351882296831dec5a04e679bb61f6a732c301019205640594e63807600dc2e14e61905a012a72fc25f04b60b0c1764e5d80ba22d272dc07314d939663158e5787b21fb2728cc75118a2f2a726c74f15b21afa724ce511a7627f47268973126a23bc63a8e210c4a185c72489ea9cab1c1c5bb4e538eb21faa12bc3070696215405380ad04ae168a728cd3b1c7f38fc4fd4e4f93da19442c989ee9c9b19444f786570b2627b2725c69f04461b52724c58d13dd38fe40a89f69a77000c69d8e3e9c8f205c5494d3b9886378c528858d1a75391635187da9c8720545494e3f80062a6440a8e3e9c83129c2df4d799c0a35e271fc003152538f6162825c90af163453741e383c6215a70ccddd100137fe25585be9b6b17944a34aff956e1b92001caff000636d46f94df78d821b1c385849c9be7205c6f94df58b26296a6f9cc431bd718945254dd38b16261a6dac00315fe163440b8da39c2e29a26c7c8131a95361e1d0894b8bca252a61ac1110bba30d257fc00315fe352e40b8a9095ff204c00148458ac2161a318cce514f101ce2c98a5e800701cc0018105000601cc2c68d4a8af71d8c35f41059bc62932001c07300060dcc0828de313a10416001837300e615ec1b9859f1089000e0398003020a15ee70b89d4820b24c4475896f0bde04144008b570cba341c1ea8c430fd618a46e9400380e6378c2bd80031c2e37cc52140039c32378c001457b80e615ec32886311bee241c4c58d8e8c63167c0018d868af7167c40080031c2e37da292c6271bd50f4e2fa85250bf501ce0398e32875718640aa85f480e737fc039859f075625944d1891f13c215ec2c58a5f1bea0dcc4d189651002102c20687fd1b460f4c31881cf10be37a4368457b875627841b9891f134625946ff80730b3e368c5e88db514da15ec57f8dfa8af71ff440080471b2215ea6dac59f1b6938d602384dc87570eac71a4df586e62004205840d07a637d430a868b1b86312271dc58b0cf538c60238e248d4b092437743ab86e637fc40080730b3e0c042c68de5059a1f6c3528b090b7e17040fd83aa9ab3090c1ac4aff9ade200420687fd06021f6c2df86a50d2e1b3457f40e9831a02dc074457b9c4a35ea1e9c8010816103418083d30af635641924e2d902a283a6ffcddd00e537ee2c58a5e9bcb20540f8457b860215ea6eec58d1b4b162c6a741f18b16296a0bbc6f516cd01ce0398da51002103420581f112de24c44ea89d10c262f1c0bb41f19bba38dc6d08bc714d6189c31181f09bbb38dc400840b081a37745358961133e05da6eecd6f1c613696328883d94da0b3640a8a6880e738b40398e39059a20f471b4cf98ed61fda41ec6270c4638cc0f8c0cf06e22004205840d0ffa0c046d18b09064e35bc0fd81f11bba20ec5c0878f10790b361668e368af70f4c67c42cd8c4e38cc400840b081a0dcc6d18b091ade15ec6fd8e3a80e7195c0398dc884af0ef41db829d059a369455440738cae095c6ff83710d0a033c0398095026101ce32b85ef00e6379212bc6571bfe195c6f282570b26261a12bc6570cb617bc1b98da31612369471e8e3b04ad38f67138e3b8b262522039c65b0cba3774205807284af0dcc58482569c5b38b45e38e369b9f1dac3634bd186020f4c5e84073819e0dc432d865d060237740398dcf064d377606783710602368c584832703e2377401b8035025938b67168e3993c238d640a89dc9c5b38b471a8e37949e20545254e359ade38c4719ca95102a2a3a718c801081610341b98da31c622c242bd8965102a25726e5c09b012e1a4212bc3731b96095a718c3731b7938be40a89189c5b195c2c98e2b94be205452d4e2987ae1fac14f83b49c4f)))) (q (q (ReplayFast.packedGroup 6 0x108c1ac84391172095c21188fd1e763d6412b864b0ce63274048824912213b26008800f001a019c48284d51e76095c7648ef301de343c1ab8f591e1a24927acc80910221b7c38c4f578022003c0068f0d8e2619fa779c011001e003412b835b0806108c4928b490cff163445c406789aa23f4008800f001a19fc49787df00cd3b2612b800d1bfb0d641ae89158842046a33fc00f001a004433f88d51e7624342408011001e0034764801e91db07ec63187d915e11356008800f001a13546ca88ec89ab00b401784d50ecb0cdc47844d591fa3c340188f3b121a0044007800d03f632f4779848108fe24bc26a8aef0d66244434a8f5711b63a646fe87651241135679d890d03f60c4c008800f001a1d3c26a89150ea2205449048f98f121ffa26ac00d0022003c79d890d11fa1204497825504ae37f446688f906b2087c5b884d504b523e612b84170846392447c4dfd91fa095c008879b1b4e1b9c10f825904b60bac0238c951bfa23a27abcf3b121a095c47188dd0022003c010800d0fb21a64349869506460c9c48888db030a369c5e584a51036030c05388e90b8624cc6fec5d71bf93bce79d890d03f60044007800d116e1ad4585874f0d2a244446d879b1b4e1b9c252821f09b6096473cc57505d61f5a65ec4750d2e1ad263dc8dd00420c14181881a96b70034007801112420f844068e4892d715d427d491d81de2d6a389c6610b8110e632685c080630044007800d087224bc389892906c619fc46a837511d20dcc4768f3b121a00ac017896b119a1a4c48e8271043e1b5c01885e10bae23f4257890480633cec4868011001e003421c892f0e2624a44b588cd06c619fc46a837311da1a4c015802f06ea23a448e8271043e1b5c2528257006200b40a88dfd1cf207244828611095e1a4465e88d6923b00b401582fb08a624740a8496b86c60044007800d087224bc38989290cfe23541b988ed04ae10ec652491d9e76243434986cb005600bc2f085d711fa1c6448284af18f609da389c3630022003c006867f11aa2474469837111da1c4c00f491d8bc6019e40980668873247421c8363001e0034008802f005a0cc446a837311da10ec7ac83150b46189416489208877095c008800f001a100c211892510022d44328896a88733d5c47483630022003c0068ef311aa0dcc4768f5512420fa447c83011eb2095c015802f087610e41ab82709eb33cec48682570022003c0068ca519ca2332779c3cf0022003c0068ef31e6624827abc363005a0044007800d005e0dd44788ef3066224847aac3cf1e653d4e2b887449ea31ecc33988089e9f068c0d288009e9b1f244044f4b870e3d260888b6c9e8f0d841c3811a9e8b022c08d4f4385c609327a0c6c71e7f1d3c3f54f3d849a0d8279dc919006200bc36387cd0d893ce61bf833697af2f5c4114f378de21b122a7c6910a9e15f279ac47315793cce31287ec9e630fbc19c4f2f8c3a1fb2796cb5710a93cae2ac86d29e530b743a34f27852210bc1e64dff8cd237fa792c69710453c8e0a68151036a047a790c7010fc53c7e3268c1a80cf01940338e790b1a191a655c22919553c7632888f49e2318942d0425784ae2476788891c9e3718945664f118022003c0068ecf902e007a6cacecf003d25ae49988f58b2622e2389c7131d9d095e12b802d005e23d447883e3067123d612b88f51dfa2494008800f001a25ac45e8d951e22243278cc78f0da13c460188011001e00340178f1112221b14378801e9e2300c4008800f001a00bc1148bfd11b61b1c3b1801e9b2b3c2c0fd836905fe0e9447180211d320c9c19183dd1e2a2f2c42c8f171b2a030c0ad8f109e2f10441a581af10013c563ad88b71dc714bc3f44d9583f63b8c6ca4f138152056a6cac3691d32008417f832307ba238c3f4875b106e213c19388dd1daa03540538e851b293b8e1b481fb05fe0c8c1ee83271d32238c46e80210fce3b4445b86990d2e14bc40d80a71d0a226a4b5c011001e0034785896b1dc53c4617f88dd00421f6c74a8697103603c406180b29e1f033c6aa4f05882203d41a5496b9e0a25aa771cf0b1dfa249447a8f0d06d20bfc47188dd00421fb43f48d0719fe370c1ed874f1e1e24343ad8ee299e733cc3f44f0f806200bc38486c89e170044007800d1c5e2482784c651100217d42018153078d3c1e06788e300422f1c2d281890a5e3b0e1f0882911150b2640a801e84af23d477e88f905923c1c76188e9124a0044007800d1252248477988d506d23c2420488e311ba00845a88cb70ffe2d5c12b4f09801e00340088ef311aa0da44928409060e00b4015892f00060e741a580ef029a175c5a889049d870044007800d1d863c244974ec3924a00340078011124224a41b78ef311aa10241838031005e033c1a48f0d1e1624343ba8dad0d9223343848ec29e1b0044007800d003d3c2e193821f005600bc0fd88ed05f609d438a8d5511f93c264928ddd1a353c1e006800f00220b244098920859323e4008800f001a0b2446a8e171172310c782c011001e00343128f038b1a24ba164cefd124a23e447a8409060e238c46e802d004200bc19b833906c60f3c3f68e591c520ed467f8b57069218a45e582c90da110f622d8508887300b4015843d0872051a6f7c6591bdd3c0607f85c09dff20a444583de9dfb0044007800d1df7) (q (ReplayFast.packedGroup 6 0x18e051809d0cae018c5e189810b7e129427f89258e0e2672031c6571f0225b4031809f013a2bb45e185c1188e260407785b312493e160d688429f033e040314f838afa1a3a031c0630b7e311c23484a09f03249c049808100fe238404185910b1a163c57685c11156263407b80f303b22d2462a82d31d593dfe35a87d9064d3aa627f8ea90a013df603e887104613dee5b884af13021c544ce4ca98142027c6544f79882e3ddc0c68ab09eef0df419a4f0d8dee3c327bac3fd15653dce1f783c49ee327fc5158c7314453d0e1ae8f4306b53dbe00d80ea9edb0a4c3a54f65866e0ccc0cb8f649ed70ccc7b4c3eb07da01ba7b3c33706661b0436281970a8a3d9615d806e9ec70b4c32b8dd9035a16fc2ad8bbe9ec3195c3fe85bf0ab612da7afc6170ca217da7aec3e702ca06727adc59b0b3224aa7acc547033601ba7abc18b02e13cf63288c550b42120c24085f51002370c34481a905a62ae26abc5fb0be606a40be8d569e7708fc3734bfb8eb62fea794c8c50d121a2c2bc818115813c764bc80150026005c4954f0d8dfa1e12785c029004e1ada783c6e70dca12f412380429dfb2f9418488229de70174463875e9de31aac7504edd81be039c0b84d0f817a343a765c96d002a005c00988d29d5f140475784fc9d730cdc05c8c8c9d5711642df4aed810201fc041858d0b7e19344c6400d801a2bb274dc00d1d5539fe0068e7e968300345a04e2f801a3ae26e2c00d1d3536ee0068dc49acb00346dd4d39801a34e2698c00d1a6132b60068cac810f00340434d13801a344a697c00d1a5d02160068084807f003401f4089801a0222020c00d0081010e006804292cf00344b34c91801a32423c0c00d0f0120fe006883e991b00346464b1f801a2c7a562c00d15892bae0068aea95930034564406f801a01ba561c00d15852ace0068ab298f7066c0c883c896b719843fe4abb8d2a1f6a492c5e10291246629b851c92230abc14a490d86d230ca482c33506720e6410c4233877a077c11949018cae1a22474c48308f62aea46ec79b0dd1143625884638a1a118a12bc69311ba095c47188e891e3170c2ac85c084af2bbc49b825691d3364c5548259054a2082471c2271baa1b5246ec1f904af07cc55e4125870a105c65240cb83ea0c0c193402b870a0d7a010c0cf11d9004608b835a801b095c015800d070e23a2007c7b11db5003612b802b001a0df4478400d80423cec4868011001e00347178e99124102460dd811a806306ec0b8402d8dfa2daa010c00d0022003c79d890d04ae00b4488802b0062238c46e8021070a22f40fd809106560c8c64380cb0fb222ec35986b50e9e14c45e58c7b197a235c4808bed11b624643cd86fb1bbe1b9c482821f1aca049412d4901801e0044006892107d22402048c0310022003c006802b04ae3cec4868385117a07ec04883270196030c0158257070a0c4c49287db1e76243446e80210d321a5c413888d16b524960188011001e003401582571e7624341c288bd03f600b448888e311ba00844ab88bb082e249435986990d2e3c5455e4925801a00440078f3b121a255c45d83cf0e9e1f9c3a8891911b60f1c1e2879b02a60a443a285030bf222e40b58edc81230f3c0188011001e003401582571e7624341c288bd03f600b448888e300421f6418086b30d6a22ec3a78531082e24043f3875107ba246446d83c7078a2f2c3cd8153052231ec65e845b11ae17e469688b9098205ac0484901801e00440068921120222e43fb880d0c223c244924765895e198e32685be80cf03dc33185c080cb18843f6402d8d9600ac12b80650022003c006837d070a00b44998efd0eca22e476588bb082e3bc40b888e5078e24841e787ed0c3a019a778c257001e022c08b8f3c9d970cc44924ec98cce2002480c58d1202033c193832b06023c1a47ec11706c11d960068011001e00b42c98932805b00b479d890d0022003c006802b04ae0df446a838711a6238c46e802111fa20043fe82d30eca22e43898e950b7e03dc0798eac8ecb0044007800d0056095c1be838711a60e140188de711fa1d9407b85c091fb0044007800d0056095c1be8031070a0e1c46986690cc219ac45c87659e762434008800f001a1a4c46a88bd1da207ec12b833d11c6237419888fd0eca1b543ff8d95844e2e2a47ec011001e0034155832b019e3c0a3b2c8e311ba1e5455488750f123cec48681fb161614c40108d9d0ec20f74065832a86631fe4724402b805600b677e8924805700ac008800f001a00b421d8764805b0044007800d005a22f2017cf0d049900b6785803104ae0044007800d11fa22ec20b8359043e00b46ca88d4805b00b401783e30661365679d890d11c600840fd8f151d32341c12c883b10fa0bb416382c50ffd23f67858f3b121a00c44ab8ef08ecb0044007800d1b2910ee38a801e80cf162c497402b9e762434016802b0022003c00688fd00ce10ec48084811d9224142d085e70eca18944748921029a03bc6ec8eca9d9323f421d89010022003c00682571d920d6c08888d30ecb00b40178ef30ec93c361728f289de73cec787890c9d930044007800d04ae100c21189251e3a200275dc61d0b4110ee2c5843a8cff194433f44d588aa1f5440c443b84ae1354077843b06b5135676482571d760044007800d00ce241426a8f57124a) (ReplayFast.packedGroup 6 0x20403f88ab1c3a1fe40308d3b12fa25c43538c2f0e9e018c4d28863013b0fa43fb40638106020403f88ab1c3a01844b88c2f03f62c2c298869300be25b4493809311c2341c74c8e950fb62f2c02e8305103622d422c8cbd0da61e4c6ce857d0396197434740618106020403f88ab1c3a01841808ce500c501ee42986d080c730244d0806100f6017c4b68083010201fc4558e1d06ea2f4465b830104aa249c049899500c625e42048d1b155e0d2c6a686511a022aa4421885b10de3854119406381420274031407b8142027432d8b811a3626544bc806397761bf44ce40618106020403f88ab1c3a017c4b680a1013e024c470897d17e226946838e9900c201e403d865b16ae2d846e18b810ffa100c31489950f0e156c41d899d112a1bf42098c5f19321fac4c483cf16ce11543738981043e38940938bcc80c330244d08083010201fc4558e1d00be25b41ba8bf1134a3a646838255124e024c47081030eb6017441d8821116a21c40318979070a105c0308ca5079e265477888531552072c32e868f100215f470884d909ae1ad436b81f50461214e3ca87ff059e3eda031c375124e024c03141039a0e0dd4493809311c21fac3f483cf0c520184410897900c70bfc7828ee080c3028404f8385082e115202fc083010201fc4558e1d00c625d44c48bdd130a048460489a1124e024c470805f12f20da467f8061073a25c40fd832701a203243ed8ddb10a6218408181cf1d0a2d84554406198122684041808100fe22ac70e836912ea26245ee80a1013e027462281ef03f625c4138821f06920d3420180ef08aa33840a3405f92ea26244c288ab18121fe435380a1013e0274030805f070e309408881470bb62db406080ed130225f400c84811c92086c2d48c0104f618945ef871897bb30e417f8e1b12f125d6041808100fe22ac70e86570b822d443fe8b4b12ea0d0c0d682d306023ea24bac657124e024c5a887fd0fb61a4c34a8f6280c7020c040807f1156387460489a10d4e028404e806100c6175c2f089891302195c7208d7912ea0d8c1b4837312f225c45ff8bdd03b21a6410d8c0104e2265410f8c0297ff38146fc8bc3016626540778b3897bb30244d08083010201fc4558e1d12ea0dcc1b180630bae262432b85e113023904090892711c2206c1a0882d0092384c5ee89a516a2249c050809f0126100c7138bff08a92f76041808100fe22ac70e809311c23a6472849758106020403f88ab1c3a018c2eb89890cae17844c08e411af2167c0908c2912ea2f744bc4d798cae249c04988e1060a0c0c5a887fd1696170441182d31f092f7632b8083010201fc4558e1d0ff21a9c050809f1af238044b88d3b03f625f4191841717b935e6041808100fe3874493806111c207bc10d8323064e07640c28d789c03028404e8c0104f609c44ca821f1ef525d66148083010201fc4558e1d18122684050809f013a0bfc62281ef03f625c4138821f06920d3420180ef08aa051c1e78974988b0bfc050809f013a243419383cf0182115462281469853018c2eb89890cae30244d085e1130239042cf81210106020403f88ab1c3a249c04988e1073a0e1c4b8897903f60bfc4868327030a381406a884b108e206c1108349081e104470048ab985226145f889a5010201fc0418fbb11553a5e1eb8e9691572fc44d287e90fda31f43a7875b0eba0f3c4cc899d1b863d7c1b1844107220df44b889791f8622ac4be4fc399fe249c04988e11cb22abc1838bcb1a021b427afcc29130a1fe4050809f08aa32a62018e1898532fc44d28625133a027c7e383e3195225e47e18b7f12e21fa463e874f133222ae1e28ab111561d143c3879b18522652455c153010201fc04185031ebe22ac4c64fc3810201fc041840316a23f0c4004ca986fa32a27e3cbf1134a18944be89270126020403f88e1010639647108fc58cae3f0e3288f9b9f3626227e0c0b901d53efe1c98eb297e320544ce4063981226840318bf09f7b1a4c3584bef8d4e218c5f74fbb8c2e3eaa7dcc5330a5a1a425acc65b16b122ae28d88aa9f6f1a4c36a4fb58ea21a545f686b3079e07bc1994fb38c2e31f27d8c1e704313ebe13d827903ce086a455c07f00be22ac00c829302dd22ae0408061115605b414a497581820c9407289748147028c050874f0ea21f5c37889909f5b011c7084fab8b1a26327d4c92701262e2a7d3c801035a1702654c41719513e9631787ec9f4718b423e85a09f4307ac1e64f9f870a32926f4c55d1bd13e761068338973b2e742d04f9b8b26263254fc6f7153d3e6619b80b519193e5e0e5868a84d70d84135835a9f2b05b41e54f938ea21aca7c8c84f01a53e3e3ad87e89f1b17cc39487fc9f1305fc72ece5d0af9399e30e87e898730bfc1808c3912f12ade66c824a894f18442d1406380c626547c484a70de22672253c063132a264432b8ab71302376440087fd05a61e1c0d689270126020403f88e1010637fc2df8aa9108612942538e6712f23e343778e1d04823a544b8882306e607ec0538305064d399e49388e101fa0d0c7334f8d8cae376440084031f1703bc5944f8980c6265457fc6570ffa1e1c57f4f8799b22c5c1254f8189961b925f0cbe10ff9311e0a8814f016a047a5cec471173a1fa2576c74f0fad2ade0318ab7132a1bec4ce4ab78cae028c04e8ab709fd))) (q (ReplayFast.packedGroup 6 0x1e6c3ff87fd14ae06c4332807a99c7162c76e8ce31dee297a671cedd0b1616442c789330b1a296c80387a90f5635e400a87eb0862338a803ca531f6629643a38fbb8e9e1bb276ec58b0b22163c499858d14a60a4c52c8edd1f66297a76ec58b1dba20345304edd8b1616442c789330526296434a858d14a607ac14383a5130e25243fc87db200e1e1c3c787890f22295c52d86e70dfa274c76e8a5f19221f346a78863165627b476883050e52355a76ec7870b1616442c7893303d60a4c52c878914ae1bbc52d86e70df6132c0468a2f0dfa274c3c7858d03d2261c4a489031f262fb47dd81fb079e20044f68403078e3b7419c50078ff237743fe50058f6e20242b686eea007105c1ac50018ffe2d5c5df4f75850e0f1202fc05f1ee93d6602f8f589ecb017c7b24f6b80be3daa7b3c05f1ecd3a6e02f8e9a9683017c5a04e2f80be38ba6e2c05f1b8936ee02f8dba9a73017c69c4d3180be34c2656c05f195934be02f8d2e802b017c00a401380be004a00bc05f002d324602f8c908f03017c3c0483f80be20fa58fc05f163d2b1602f8ac495cf017c5734aeb80be2baa027c05f009d014602f805095bf017c56f406f80be01ba561c05f15852ace02f8ab29fff0aac77f4ffd8a6220da7fdc1fd15de0aac1914ff98df61e9426086e89fef017c4c08013002e005402186e89feb017c31b863300dd3fce2c785911fe30cdc102803e801b0e040064f938d2a3e4a7f7c2b704353fb61e68feb831e05c2705c05f002e382a7f4c05f19221e0a7f3c05f04263a9436285451ec93f965f58fe38fb20d3208cc59702313da602f8f68801b017c0068eb29fc303841c983349fbf195c3128c0d1a0e1a2c5e38dc310023d3c1698c489fbb017c37f84fb09ee17940274fdb80be2acc3a34e0d80be005c7064dab80be0d743758dab0dcd2b1e0e28ac69fb30b941254fd78e961d1417082949fab017c00a8013002e22ea7e9c2df05293f462b3846b0a393f3e00e8517052d2c0e3818b029f9b04541b04fcb840e34d27e4c01b02353f1e3dc88089e7b184c79e4e8783763a1a7e2c6f10dcd3f0e0c288209f771a545f6875118fa1e443598bfb03120a9c410865d15513eae37a86e69f5305941e54f9b8f1227d26ccc7151b313c4e1b789e483ff08a411681fe9c3f17e42f981ab1e25157e2af8e1e86a3102418383509f0b39244f34f7b847a2ed27b1c0b102b53d7e13e87389e4b08ec13b4efd84921b9a778c2b707893b9640087fd0be60b4c2ab8bbe9a431a546904ee193ce0c1c4f24ead8c9a1a2274ec0690c913a1e05d816e9cff017c0098e7e89d313a427685489cef157c29a85869c9b08f41ac4e2580be005400b8013124138162678e0189fa13fc29e84a09baf1d3c3a28d1c9b57070456f4d9d809a09ea6ccc04d04f1364e172898180be26026bcc75114b21e7452d4d4980be19e46a4801500263c74020803f06c134ee1898d3a9a4709541984bc186ea2f02608c7251a451ef63aa8c108f77017c0c6806e8c8b1eec04787bc8c83190403586449acb1f6477e4d3b84aa3922474c02711d1338601d8eac80071fe40014c5f8072364a624c097189131164878d98984b1ddc73b455388be154a607c69b181d2fc601d8e8697571eb43774b79870a3b925b1c45b1d39078e14f81e293530b746eb491183d224424d2c4fd0ac214024cec05f002a004c00b88cc93332eac4ca4091817602424cac05f0026005c00a89669323277c1208a809313017c5b14981802a3592492ca991bb2297a041c38f1b69017e02f8bf1010501fe3128bc680bf017c4c8807f124a26024c2c3070699249e1be842306b1020e04189a482070c1c57d40a388123532049c0c10669020e081874f00fe260402f89910d7e020c24c89848107017c4c881030c4a3932040c019041a323203fc99d1022267440a89a9133a020403f8083134a024c4cc80a31849238672c8d7a8147040c3c3878901462652049c9a900be26444ce8b79132a040c4938093010201fc4708083188a1ff45e187951312164c4c686170fda1a2c1558f4f1e513116040807f01063f1261cc6510c2e1a22614c0c3064d30966068c551f3530260f386ea980310b41ac4bff8cae2f0a5f7c6570b892f7e088838106b92f766468f9900323d0a5e9c1e70d892f360778dd897930f541924b0b819e0d9c19249a18cb62e024bec0e5072e0cda4bcc391066525d61d187e292e30a9c15182588207040c3f4496d8d262f12464c0ef087122ae0f4821890c70fbc3fb486185261d1a2f6c23906b1136600c80ec84670e5c2f080e51881017e02f899c8207020403f80830c4a185c7d58984814300640f38c8c813f0bfc1a6406388463e7a02fc05f17a501862118bb480bf018c4ca8083010201fc4558e1d00c225c40fd89270126238404f89a51a0e3a6478a8e95106e017c3ec83051da2208c65e899d1792260202fc8e1012630244d08083010201fc4558e1d00be25b41ba809f134a3a64683806112e23c5441b8e9503f6249c19387db01863c9204fc6a700c6232460489a10106020403f88ab1c3a1fe40308d3b12fa25c40fd805f12da0dd449388e107d2027c1938c2b0182030c4c28bef0fee3b446d585b90d2e376c2c588a3131217b42688f60813f020c040807f115638743fc80611a7625f41f489710fb22fbc76840638106) (q (ReplayFast.packedGroup 6 0x1ac034849d09ce13c437a870f0ae61ecc14c81ed08460942867c625148942fe1df808d177a006400e84a100d605bc865840308e242fc307866d2146433621f87f6a19719cc30750bf977a100c23890bf0c1e192c40a90c0877f16341df50c998ee430a863ca7314aa29c451990c5895e303a861c6b5182227d40fd89daa1331d447684d259a4a2a62701cc770ffe1ad41e14c1f9c062a221e1ca730f1229c21dfd09908e20efc60f83c30c96205420190c1900242368508a98878742641df87070b261f241e14c1f8e0e19cc3d4859307850efe84c801d08e212845de849f00d601b47b686fb0e2a42fc8468609077e08740f483e307950efe325808f0032100c1df87f7216e307a1dfc3bf03da105c128508d803a42645de87c9211942ee85d8a82a17342e454c50bf8ce61ea484650bd8d6a29ea60fcc77183e200485c50bb92aa291c4f98fdf14ad42e64f18a7b1a523b444fe50b786723a2c07550b5873234fa60fca791506278460f89faa1672a6432b8a5ea163195c52a50af8cae295a856ca930cae296a855ca5b214b42942df50a9952629fc5fe8a86a14f28f452f8bc31505429653f84af147131de63b8a730d3629c2851ca91211e2d44850cf1114a1427e7b686450ae5427632b8a5ca1371a5476850998b1a11c404e9093a1262a4284bc23903d942561998339072e03aa849cf111495424634a86b4a11f3c4452043c38d7a007424e85370a7a183c2b983c3099a1b840f6508d8b1a128424f853d09ce15ca6d4c53d09392ab655687db081e36a2845c75b05562b02844c06f0a2a34ba843c7470ece20fc7d4cf691f5142160e081bb0799420e2028407155142061098391067541fe0e5868b035e04ba83ec2270f1a1b52827c015209d41ee17d86fd04f1407e037901b203d3c961028f24a0bf08ec82f50798dca1bbc37b824aa0ef1eb45b350758dee41ce1038ae8a0cb083c19d50638dee1b9a6bac1551ae92b1e0df83cd158e0ac414b503fa07e19dc40388031a92173e124836120c6173c699503f8b2e40fc4049065194216540208360a07f10cc21a8805207e26542ca8088a0e30d5c377506f90b2056a836c38706bd41ae1778270a0d304341af5067898e010a832c1172051418e47e83611f9a40a482c803e91fb10d447e50619b261baa82fc6f70dd5417637787a50f4e005282dc11708420d82825c4c90842107c8255059898e1bba82bc3851671415620b83c6a0a709041c286fd20a336ac7cf504f8026005c484504d884226241be841f1cfe0d72825c015208141263d887af1cfd21ae4358836a08f045c21a8ca10b2a165c04250458a363f5a7afcf5f0789410e1bf8ca4a083131c2648013008540fe12380150f6e334281ec01700260054499503b86fe2ce281cc7b3101140de1bf8e4ca06b3234075903380d20862818c377008e04b262dc37718b540be3738249133140b615a82fca057083419b50298f6e1ee473f502780a6179c0a65025842a3d943635023885a202278cc7911e3140861c38b6ca03f038419a501d8c3a17e280dc3f707ea01ba80cc74d128626a280bc5990b3623321f8c3f11065405638b85df071a1f8a809cdfd04720102756c6131d5940461588298a01f081c362500b8b1600c46f2ca5d1b03205c52d4d3f840a0cca367c6e71b021baa2f8c49b00f7083436340318b16163452980311436379452f8d3f14c201ec805900f140a100c80985f1202227b203dc58b14b634fc5308de514be00c450d85910b1e24cc2c68a530d9e07ac0f390150812281411c89d31a7627b41be83331a8a0f3c1fa807b1a72295280ac58b0b1a294c69f8b2b14c11b3e2c58a5b1a7e29840188a1b130e252480a87872026281418384091e2e0d2468087db0d9e295c80086e70d2a1bc452a50138b1634fc530858d14a600c450d880b2025405653087ff155e100c502901386b22ed41be89d31a7627b2808c58b201628141b185910b1e24cc0f38239066e274c0728377136d403e2c5900b140a0d8c2c8858f12660d641ad823913a60dcc1bb89ed136e03941aa500b86c6162c2c8858f12660da41b7836d13da26dc4e980e5153934fe2c58d379022296a2d9c20d0d8e16cc19c4ce3851e0052405c403165516c612382390e4110062d883ff080234da2d8c339201616c45a087f68063162c6718a5503e200c440583cf0b1a294c40a8d3ea01b0f2c0de81709017162c5308ca910153bde20c80149017162c2c68a530b22163c49983c503d23bdc4058a5e9def1dd477b4aa38f12295a405c6171e1100c60f8858b19c629542c8858f1266163452980311546403c037841d078a0f1c146815302be202c00a8a5f0f52202432586170be9402e0738338954710741e7858b19c629540f880310b22163c2c68a5315460fcc69fcb0f14bd2a8e499878100de402c10582b114b236b40f683cd14ae087c69f869b15461b52018c58b0b22163c499858d00d601b469c81ef03ce07a4106900d13da0f3c4868a05085a0d8401883cca01f01a4143900d878a0f2c2188170a0170a4c3a38f6d0f661472804c3e707ca01ba803c6f513313bde363849b0b5e3b763fb8d7987e60fc40374d3780de2d0469b4ce38b16296c2c58ce314c216345298edd102a297c03d83cf19520f1203dc9871292240c5f687eb0fda29643a7875d0eb618843a38bcb0f0e) (ReplayFast.packedGroup 6 0x2343e151a78e963f5c0f58bb4a32720348c951a594ae306c4de51a386c226048c88040a343202487e860e85970eec1db82cb0501467e50d915f188546762d28a4aa3373c444f551998cea0efc7a651938b1a464a583cb0711dd465e1348454a32b200c8c350cd802a43328c9c4711022424a8c8c24306c146365238a41178628b28c5ca8323032d145454d359a6a43a28afc6251481452e889910522ee0052336c66d22be452c2c6859b0fee128424f8bbd079e01ac27984f5231a0234045808523021d143a581eb23161f0c1fc8447089a323c38180ed02a2320c72490ef13cd463e2d281870b4146068af914b0b361634250806b093e13cc27a85930cda20343fb83f9088e1134076815123021c0c8098c7719061f6a8c6d15f0b1a2ef48a5859b094201ac0b7860f0c96127c27987f70b2619b48c583f9088e11348c080ed1882404c876518b901a457a8c4c3071421461e4ca8d3312cd461607e8ce0a217442c4ff5183816a00fa876ca9321da283c2048a24a3031fdc8bfc3f9217d45f61c88336a2f742b43fe517982de338c2b8860ea2ef1d14170874aa2eb0da41ba89aea2e7287c5578a08a2e3283c8b7cd1b144945b65108d1b141545ae50789f706d20c928b4c01322cf005400f5165840607b28b1c08b0f8545866698cc70cea200c5d5874705ba26528afc66d22bb11c42c69092a2b73c445245159841e0cca8aad1470ff943f62b5851e8cdb19b42c68bbd1a213b862048aca9d0f338c3a34d21837605a41b081eb0109320e6418ee08cdb0efc23888110b1a164c2cd8bb10942127c5de86fb0e2a20540358e870c9634843368d24a1cf0d6c1ac803f048639fa336c64b1a2643f4873835b06b2087c1aa8be90cd93a1e3078e871a4a43f45949154a2af10245014d219a4231dc515915397c62852873cc7721ce1ff41be8f9a9a43454c6908800a29f28a42048a129a43453c2048d20a2ab31dc7b8911717c6453a8a9ca2915062a2c50991518f122aba690cd21143d453e8a78a089a433484511514f941a350468f426b9d0e09aa8a6c1fb13f5452e31a8bb0a293291486785a0a28f29fc3c48a86a28b0e5419a514394120da44f84e03942a27f417f8e02a28343ac145913f8e8e1d2c28c87c2a27b0a1c89e45fd8bfa1d142b887c2a27b1684497513b944e310c4fc513986da2b2a89bd13714490efe2cc83bea26f310c4fb513586720ccc1c080eaa25706640cd8338877f16341df5123a03642021dfd123077e2ecc383912aa2673924898c5a1143144be80d8332a25b2864528800313d544ae30884710b42292a894c381066d449e8758436a24716348915125a0360cd288fc807223d448e1df8599176144862d08a4ea23f1fa4548511d9ed20ce288dc7110dfe1f0a0d3c1a7158144662cd8084a20b444c24e806d1fad43368828e24877f43341df51179516284c5418c7313c137ae6f587ec9ee328847b889cc96770e2459d51158f822652889c53708ce1272871d0dd06fa14dc19b90e30c1d443e5138a97000627e21dfc3bf0b1a443a888d01b0671443e2cc859b124224bc2388f10a21b008c473510b9436306c4d851098b32166c883c921220b3c4449751039c9228aa584cb0911ed3e6e7cd89f2a20328541b489fca1ff0df44a94bc9944a2f244fb50fd9c92288c50f8a29139a279c87dc751213543e65458789150543de1cb8334a1eb16642cd8088a1db200454950e3816e438a874c5990b36021a278cd1d0fd5128e278853d0945139e2738465093d0efe2c683be995729fc4ee8a0f138232ac52d48079a3a2a421dfc3bf003a201c87486bd21da43d400a816b038a183c28f8515052612743a386f50e0e1f0a87ac2e321e30a340f650ed885e10c400a50e9900e0efc5de90e9038a3bda874c60f02d63bda851ca7111f229ca403c3bf21da139c2798471100e1af424b870721d2147c8758015038a43ac00a81c10806174487890a2a1e742b440050f1a1d6109c00a50ef944e28645e089b0a1d70b9c16f87469c07278c54b89fd06e6278c5428acb1429201e1df90ed09ce007423884a1177a43ac03590e9002a0b9c3a288071a6607bc2018c770d6a380c53d4807803205bc403860ea1db007424f849d0d7a14dc874d0e921d707140de860ea1d300544c482df03d9439e0018a29139a287c84c8a22a1cb4374073820900dd438e0c6816ea1c31c14860c70d217f39245124c039c9228a25c7ca61150a300c51f43bf8b1a0efa2d8c301171d0efe1df808f011a00742018471217e1af42d8850f0a32127427984f50dea1c3c38390c10b26428a860c5932181436e1808afaa1b305340a7819301d94306211825103da0a641588441088a311c19990c0a1a31a6c61350c1949627dc5e789c08b6342fc35e83bf011e023400e801921a210dc86c85b11bee01ac036816f0c1e15c43a2829903da087c38290a88cdb29245fe8a468b630efc85f808d011e434421b86bd080611c486090db0cda15c43a285b1092e428e85190df963e1fda86ed01b21af0df419945b1803a12742d890d6a1b7023400c860f02de063c3fb8818a1b31af4047801d198e1bd4123849d21af07b40368298a18302341df90d1217e007400c840308e21c1c40a849d00d605bc307864b2181435651b90d397862962868d0bf0d7a0efc047808d003a006433990cb02de))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5c4528e50a1a7434c53e50c98fce16a284dca5b141e306c4e05093921a24aa763c9d90f12276a688c03f00820d8c1b4835f12551c460b583cc89e72a2453989f513b628340fd890c899b15b42b886ee8783091400a416982d213cc238858d0b360f0468884cd093e2ef438b87111eda23544608ec7202d1c461e088130b1a0f04266849f0e22426c548859b1a22007c40384f3094201b438b821d09ce2ef42518169077e424c0b58cbb078d424e65d9092a137203c1e044cd8b1a0f04688859b0b2605a41df870d0e16444c2668f6d0e8a010446b803f202e24cc45e878706c212bc7ad82290db113361e088130782163435e8df70a7a164c688870b099a444c382816908e23dd44078593150e426c0b5914b0c1d426e2c68593238e2a4c8a5909f21e2087c5fe5093878e3364304909f21e13dd62cd801e9a231bcc37f849e878305a404e858d07822ef48ae8d1107823dd48ae858d09e6127c38a847118ee45248bf90c9211f45344f04f7582d202741e0858d093e1bec8ae4edd94f227844fd909b1515181e0438089010a44521e0c59b0b1a11c476e91070c0e3b742c686f522261bc435e8169077e3db41e0881895b7409c52543c1a2c20f0466c900521e10f061e083cd03da182436f88088c0f3b742cd858d08e2441c2c9858d09e63b74303911302d211c47b6909315b6423485d915b0f12303452090ef0b412b6e76e858d15b53b7604e81688c0f16340b484971dba05a41df84970e0e166c238910708e2181c7ba8f6d211d3dd630682b1878e0f3415883e700dd181e7ba86070c123db41e383c107993dd663090fd0c1e059403783e51ee94666143806ea1fb43f489ec60d22670a4c1e64cd59ed2335488e44f38b1a13ca5d8c3e31f7d13ce0b483bf08e213cc308854317623da435e83c5078e0ce40b6913d0f75051619c81450665431654c8a8314be2a2c8628a3c89e705a41df859b09e6128424f806b22661c4400f83e3078a07a413551798c4a29228b0c16b0cea4682899c4f3093e05a443191330df62064279849f22661bec0b48863094201ac27383bf0b3611c48b0880722923d340f786b6a26713cc0b4849f077e45e438a859b094201b403591331e99464e6068a58a2ff1ad48a4d14914f145e627984a100d605a42cd871b003e08142cd8f4ca26708640f48eeea213214c56050cb8b4a2912279c1690d7a342427943c187820a348d090cb22114336874829689e71af40b4859b09e61bd486650f1a1e20052884c675002913ce35e81690b3613cc38390cd893a01ac7a650b78c120f327a6c3e3216d2b6e8cc81690b360efc23891091e9a19cc3048adb219913ce0b483bf0b3613cc58b8720a2633db404490e38e8a45dc3e144f38d7a125c7b4911d078a0f1c3dd8287003d05a60b4881309e543868da811a9a2b023c68a50a3860e4382279c58d09e513d6124835889e71f7c8988169093e1c4438b90bf02d21f7c24f86ff0e2e1c4427a84f309422ec489883bf08e201b45de90e3072a2a4c899833303de08640f4874b144a31dc35a8a090812428a899c3cf2266201c3f59116a2670e548bb874b0b26166c488917f1919438e1ca8bbd16863a4c8da8fb121c646c41998d17079e1d142788a908fbf16343ef50e186d62b3a3efc1690d7a44c46fb806b0e162ecc870870b22261c3402986f30e0a1af41ca9133066e164c2cd80eb22f21f7c8bfc395089a311c8da814ea2f33434871914b8c9642aa899c59b04d532ae65589f6a263203c0b451218cda291a877d15f14bd409e3128a908cdb1894541426b86720ccc1cd80ea82d319b435e816904d618d45d9870f0e0e43bc31a861108e244cc31a85430c2211c481350ef901a09aa813d111018216a4525426b82d219b42c685430d7a11c4324861122624484621912b233505a6336919302d21fdc13586f10dee45fa690c593143509ae8c98d210cda05a43fb83bf0b1a4744889849d00d6205454991470e4246f43fe864b04d6183a690d179198e19b437b919302d21fdc8e883cf077e437c1fc83fb07fa111c29b849b1fae34848a58e490032320c8da89e701da164c81390eea2f319b48c981690fee47448e9870922f1474e3fb91d1102a1c828e8c497163d473e07c8d82a39b288c4ed91cb9dc228328e4ca8913be2a046398a10a36336245ee41698b1a05a28d4c359026e0d820b4d1930cda46a4378870702d246c42389113093a01ac84691c90c9605be307859b02dd47263fe915b0f12471e5418f11148d456e8ad8a8aa38b28ac5468a8521b627f28e1c9811cfe0d7a8e0c7fd236f2abc8db51ab944a000c4fb40bb817600fa0b4d1b1232619b435e83bf23521c1c37887090b1a05a25c7ca8513c62854114851f951a2a1434d8b8e82d3023428f808b08e212740368299235609440f6808502d2183c325908d1ee2346c3fe916d0f1228328d5d1b5165246aa8dfca290c4a28628ded1472377283c8dccaaf144946d60e191b4a36f195c502509da13a2a5a8dac1bb0c1d37ae1e78deaa11f2a442c9908d211e46ce8a38c0ca363163433691a90e0e444c6884ee1860e0db47705105807e01040154d21998e444c882914b0e96328469081c30c1d3d4e28c8f52a35f195c50d51ad86fe0cca8d5d12d1806189489951a9a32620628bcc58d2226127488287450e9645dc035801922f2) (ReplayFast.packedGroup 6 0x25bc4f089cf1392274c1ea8c430602379c6ca87870e8e09f46e483bb0ff6389c0be8c9d10b638526cac4af0ffe2e4c36c840b081a1a7c7be41a7834e365271ec1eb005d37261ea8301076936563ff8403081a34ec4b988ef13d227b42578b931bce313436c869d01de087c62f835f01e60e1c4d64d21927a25ec50b8a21139a286c690833d034e379c2578c4d0ffe1ff436c81af1b2934866f384af13ce0dcc4bd893d11ee320c4ff8acb1e2e2fac207895b9086240e34f8eb68e570dcc1bb89ac8a3f089c71e43b9834e2abc4e58d3b13c9069e3c3895a834b06940974183a38a464c38387091206269c4918969150a2a5c5158a99151a278c51f8d210b26147c5308227172a1e2c0c18dc90fda1fac29987590e560ee40be81a71899372653084af079e0f5c1ec837d066607bc10a8dc90b8606bc5e14dc992d2248c4d38aa900fa208443e852105da407c69e89c683072984113821f145625a449189a7080647243f687eb0a661d6462680ef035a0d7c5548363070220844e3818703062eba690ca85151a040c50a49038e0e240c2c990c4920747148c987070e12240c8a0452787ae0f641d485271af5240e3838709120627644ed89cf0f122e546e449038e0e34844818a7d06fa164c52b91cd0f1e1e448f187ed0fd614cc3ac872b23ce20041dc866b02fa31128f3c78f121e25544c98d7b0c5e47a28f1c3cf0666083480b51cda15e1ff2481cd211206164c86aca590cae4352481c789181e2ff447c87fd00761564206859323921fb43f585330eb2240c5ca84b111f625fc8f34903930e240c3158d7aa3930e9c57d5141a28247228a8c9cd06da27fa8a0cf7122a2473453e8a0b060e10248a08e6f0fd5450653e8a0b155e25544c9830722a20db478b8f19081238a448783d923c62f2c8a0862d23d3163452351cda39a31cc6078bfd11f223cc4bb8a01095a12a420691e798be47961878afa8d731ae40b4515193b2276c8a889caa3c7264c4aa890f14fa282c3ab83071e2e2abc78c8bcaa38b464c3848707238a3924690ca171442288c3c48b951a4147867b891e113ea27cc4f28c73139147868f08d3b13b147868e68789155e34ec4e551dfa01241528c9d19310311d0e3078743079543861b08359070e43828eec3e505660f128d0d1470ffd464e3e684d4a2831fa488b5131947a427e3128a2c9ebf180c1e64e03947a12bc52f44d582d213547af86c71c06427c2cc9141158a33e41f9806f0a2a166c8985141856e45048d08cf8a13f1c243e4893f0e8d3d7e84f8f5f1525433620b83c4a17710ac2148014a13f13540b486c7213e084485d509f89aa05a43638f5f213e082c85dcac50139427e3638e03127e451c10b82b71f2a16640448085010e424e3fe86571feb164c81e4f5f902a1352701c863042a2b125ffc217056e24fc1e245ff8b3624a226ac5ff09aa16642cd91310a3218345ff829322661d1c87587c297ff16647ba45ff89aa17fc549481d8b3219162cd89088bff17fc0b486c709aa451c633820d0426451c2cc859b202e22f446d803f00821a6c1b08c271eb517fe26a914718ce17fc0b486450d8e081c2cd8599125119162ff86451c0607bc10390cd079a0f140b683cf0b32235488290928c8b17fc0b4860b84221b1a2ffc4d517fe05a432286c7127e1c44363893f17fe207410b83cd078a17fc30590090a92158c00a85931a293b6e1e78f5e9c1709f41e2464589aa2ffc0b4864502d61b1c49f83cc97ff451c63346459c06135440e893f078a0f340c7806f042e079c49f87210c8a2ffc00a844b05d12ffe2bf850f17fe3fd4740481d927e451c15b881c9c0705a43634bffa28e15fc287909f094a12fc85d8c0f232513560b4870909aa2ffc8eb8edb209e382c8eb8edb209e05ac701913323b9380e201842b1c05477636387df927e1f7c10b51db8726407a705c6c7041a476263dc0131c152ffe26a870702d231ec363820d0b262ffc8ecc59922312ffe76d91d7133a005c009903d17fe235a63dc4d51db6475c384816918f61b1a778c361125531ee49f87470f0e1ffc20187111de1192663d86489de324fc00a8ef09db71e8476d4ef19de2085a8ebc5190f3e1d12836c41720d943563fe878921a9394e1ed8e52a1a73ffc3f64b8f87b61fb243cc6d110f20bb226ac58d0e0e1c240b4859321a613548eb8b8e89ab0f8c20b837d1ef22ac41e28b87066a13540b68215041a03ac099829705ba0d7a8ebc5990b361b1c1068f5b23ae405a869d0c521a62a145288b8f0a3e28fc53089fd0c4a105c10f84af0b862f1c077906d138d434e85d91d914b2195c86951d98f12303c5fe8c0d0ffa156487789871206274c5208a2f13da19746e384a918bd475e45e8c7311b50796181822303c93a760368e9ca3ab195c49951d3878e0f2c16f8296a1a32d2c62247df856e0f220cdc8070fd105a60b485430b1a066c2cc84a08337066c2cc87de877f274c52b8a5921a228120cdc3bf02d2066c56286031d4d066e2c681690a860efc324816503360f1a8e8c9d10452280a8e3c5a1149146c634d86d6a343326c3028ea6a337010c01f85d0a32f0be480482bca2ff277453f8a0f045242a28b0d009079145763f0845482d316640b4515b8c4a280a8a6c385232e2ed28a5c2fb070a11528a4c9eb03f62742869d0d3146d441e07c809ea1fb)) (q (ReplayFast.packedGroup 6 0x3b8e3ad8ee31f79317e01d80390dad2f5e349843d1c462c440fd84770d6a208441b847b1146317c5eb42238306079438f8a7113ae205453c8223148a25444c7890b1f4a433c32d865d17ea1fb42d085a315520aac2988fc29f4b0afc3ca87ff0806102c2078a1f14120f8c5588f7906fa05ac41f91d723853e3e29885a09f0714542a44eb78a621fa2111ca79148a25444c7890b13e2088c34e869f08ee433c5fa8dc70fda168441183db1ff911de1ee8fa4844729144a8898f121613448678d070cae196c32e8dc70fda0f6c1118795108611dc188cafd18bd088e72586d5044e11da0f2c18303ca0c44111858d1d6d3d063148f8e9db7017441088b5155215f47a7868e9d6f29cc63b88151d6d22ae15788aa9d6f2924545891312b2265c189843d074d39ce2e087db035a02bc2df834300fa338444a830d08250e9e5fa862518ea38848694223862229f40c18a7318ee205454589db0b1a214c711891312b2265c524843d04460d8c1b68377141a26fc1d38b571d6e164c52c43a7922625644cb84030ff636243698a590ab23ada111ca4910a6388c4898959132e0e9c5ab865d018e01f40f9822310fa39ca75bc66b1552337c41040c78cba031a1d3ca491c460e9c66fc62f1dd61fb262fc009044612d436b443d89061d6c35843a79492244c4cb87fb0da63a3c241862d238d0c460f281830622276453883a7087a243c4aa899306263e4c6088c7d17da07e4297818915c320a444587fd10021e3c6bd83de874f29c42f783a7087b205454143a7921e25544c98f93182231f45f682a70a5e062402e8bcb115e0e9c570865d1e310e9e2aa843c862307940c1878906220e9c3fe881512de23ac4f089779f26304463e8bed181e214c47c82a70a5e062474743a798ee205447c8c0f16221e247db82290ffa25dc0d885590452089c01c807d112a104c1d387da92ef25dc4d183b186fa3ed21d3c30f0762317c22f8adc862320540c189d703ca1c7c2c6831309a2291453c898f0f1231dc3fe8c0f20fa31cc72588f917e2337c3ed8eb706220e9c7994eb7948a29e400380ab0b46432c31684869b7b0dcc36888bf0ec2015c7fd830504ad079640a81e496c7303c2ac8bfd0f7a2f9c47c81b1059e3a3c03e8dbd112a104c39bc2ff0fb50a0e13f873c83cb060c0f2896513462a0c53c8a8b13c243e44fd87fd1f6e089c1148283181d07960c18c770e3e13440f2859f0e6e265c4898a7313ea276c768875d0eb6430c2c98a590cae341c02e8eab113e1212471c8b51f051cde63b8eb70e6e0cf42cf8c7709a217bc3c488e321863e4c5888c7d17da2b8429782a703122d8c44c889f11520174038843c9c7b2fb418bc3170fb5238e3c4898f12a2275c4f887fd181e41f4141c8f90ab206c469d8b8a83cb31dc71e899712b2244c5398a7d13ea276c52483731da207ec3ae875b2186255c471847b0c4a341c6e3883b106e21dc411828303c938f663b8e3d1d6f27644f9909914e138f63c4873718ee164c71e83ad8ea23e4c5f683cf0e7209f43ed8317075a43344f34e3d8f12242c4c789d713e229543ed87fd060a2d2c3358bfd181e12c462f4e0b882e382a39bd1e10e6e27644f990fb14e11cde63b878918ce1cdc632c9d7184e282239bcbed0ea23b6a322c4bb00851356826835a848728843c48a228307090c721818287e7191439b42438d72060c26a876b0d8e0fcc121820704223f5c56287f38a2a437a121c6b9030613543b586c704860fcc8d583f90e6f08545628cf88c8b0adc3b5820d1d3614547eb460b8b26427226ac60b030613541be83f906661aec10a8ac50fed13563058243030631948a391a122aa100c32584d50e9e2d043f887f30c8a140c54387370d3629fa322c6450c1d135635c84d50fee323c13386c698cb090c1f991aa989b0d8c7be8d428c17090c1f991bc89ab182c56243f3830613545a083f302ca090c3b591a108060f1a121c8150307060c1218a9295a703bc62642438486060c547424395a638f40c18243042646b41e786b91e822a42121cc6515a638f48c9818304853656084803e848744fc35c82431d6e1e1c6ca42438ffe100c1be901704860d6289fd1a1081a102c8a3899b122e277453f8a871c96303c2c98a5b23ca338275bc6bb0eda437271ed193030638f43878eb71449405e35d876d1ec93df6070833a9d6f3adc8b887fb141e0c1c4ee913914fd36563638747041a36527bac69d0da53d6e507836d13b93ade5578a0e9c7b2b4c8c981830d721c848de8d2184261b1c1c88dc4848700bc71e8243227d31968c9818314490d1e257834718992b4e8c981832356289435c89f715223b9c3a785990d8e081c7ba4645831645322ffcee715ea1d3c56943b993d20da450041a793d60da45014183a3261ae40c18763034e0ee43638215041a3f5c28d864487732a643848a970ec61ae44f189fd14560f5418086c706e631920d3c1830ec6464c35c81a70d8e08541068fd70a3617fc35c81a703061d8c36382152326083438483b9042a1d8c1068d210ffe1e1c3a38d95a1d22442690c7631fae146c8eb84030b3622f6042808706fa470a1dccfd70a360ee47ad90171dc2166c45e43b98b3622ea0d3d1930e12443c8c981830ec61c1c38486b9034d06960d781a4834f164c69083b9034e276469d89f2834f0cf42f781a71262) (q (ReplayFast.packedGroup 6 0x268c51e8a4f1f5227ec2408af103fa432c29983b086431a4c38a8b1110a6317c5c08d6f06420114771869309022bc428483a686430c8451645098fb60a0e18d85a484471c9412b818300ae1c54111828312ca268c5418a79147a293c7d48a290d262e0457882a91002389c43a8d9f0ec10a0e11182570306015c38a85090506264c4aa890f146a291c5108e970ffa2004169840d0cda3ca43f6450986261c54485898f12a228cc5228d9f074d0a0e111831304ae1a4c5c08ee31622317c4008d6f050628641d6ce9711c10a0e77183a68447015c14182570ffa20043c384031252088a190d1311da50a0e3b483ac84af163412b818318ee015c38a85ef0642242c4c7895114e20f0c5198a7314f229145fe8c0f11f20b3c2ac84a917e221a4439862517ea1fb43ac87570a4e142414143218306095c02b871512e62f9c63b8977064231dc4bb843d062625ec32d865d1cb22fdc5fa8b3f132e256453e875d221125ce12b818318ee015c38a897317cf247c4d18a83151628f45278fa917fa303c47c848117ce1d546df497392ee25cc190c625064125ce4bb843d074a0c4c5fb862517ea2cfc4cb8a370fda12044b990c892ef291c524898311fe25da6dfc2cf231e3a3a466c20f21291f363f583170d650c8663e87ed146e29244fa8af109020c842d442578f9a095a1f5c7e91dce46fa12bc25703061c7a12bc0570e2a163412b8a4f147a2a0c3498af11f520aa424089a3123e1c946b183b1a31e366a12bc3b104ae36fc46683eb237e166c7ca88d5033e196c72c86250c52291c4a2898311fe27ac42986d112f33a645e543eb8fda1fa415583ea919b095c1d880570b361c54189897b0cae196c32e88cd0b2643ba466cdbf1cb21fb43f483cf05561d6c466820512f123568eb88d5002925ee50b8a19237e28844b6897b0fd936fe00e9044919b2334019889710fe44224bdc75b142e286447b897b090216a44b9c1851ffd23563d08e8684af0ec412b858d0306287c53c90cf2112310c4f842578b1a095a1f5c7ed0fd21d6c32d865d07d6310c1ec89f312e623bc49a910887d723dc4f3893d12f60fac51042578762095c02b8599211236fc2cd88d49b7f0bdc1448dbf04061e1c1e787ed237e2abc8ad823922c942262cc805705ee166c8448f9507ea080a844c20f187e080c84448d591aa22ec466830119c9080e10182890579434e45d8c4311a9432e51e8acd149d422601e8041072209c21d8c7cd07613ea65418a3d12da293a1d8c18307621c7a711c5151ed91c7e2c990b0876316341d843eb9a0e44221d8c0570e2a0fac2cc869318be0ec438f8e229f2b18944974e238e8e1d2c3c3860d0ffe100c1e6471f8526164c2cd90b3126623547ef892e8763015c38a83b10b32166c2c9871f05264752494c06b21111c7e38f85150e951c7e7d4806e87630bdc2cc83b107d728d4523866d15990ec6145806d0d26402402282bd1f2a07bc1018af111ad0eb61f582f70516083c15e40578f9a205402b871f030629dc54a8a8113be2a246398a110f121a4c1d883ac8e3f163402b892913f22a540c18a7715021a4c4ef899f12c2246c38f84d1149a182c312843d1c46341c5c087fd00ba20843ca88b5155215f47a7868ca18744f47b649298b1a24a260bc05d104222d460b4ffd8f2612cc3694c17955215f460b492980ae2a540c18a7715021a4c4ef899f12c2246c526843d1252289c7118ffd0b2629745a88b8111c142661be83589ffb015c305492987c63ff41118ab1078a1454494816b0522475c00b4ffda3ae106420d8c7a92533db40b689289ff740240f240738806079202bc58d03061c7c02b807314e220545418a47121e25544c984d10cda31d45fa87fd1002370c3ad875d05a63b6a039c81500e53e2630885a10d1214a47fd8f889c1b004c7064ffb8f2615343694f898c222b142d1868b0d120a6c7c44ed38d161a247a786d1116215f4241852d0d6139ce2c1854892df3a6c3fb407380ae060c38f84d100e6242c4c78951148a29e48678c7517ea1fb43fe8b810d120aac3ca852d1db501ce02b81830e3e134403988eb126225bc4e889e118ea3b8c5fa885317021d7476d407380ae35bc02b81830e3e13440398945149e23fc7718c751c463fec5c08eda9caf2e046bd88009c0f1b446eac68f17af22c42be407383061c7c26880570d262c4462f87fd0f2a1e4c4008e7300e61a4c62f8b111dc62f5c1d34dbd9af624de3178e5684473da40f2c3c7078a05947d24057902a015c2c990ae825737543ff82c5059e0962063c6af0b41015e11181830e3e134402b88eb126225bc4e889e10cb619743128ee317ea214c3ae8aa90da2031c41088b11da5015e111818303ca1c7c02b83771c0e04ac12bc593216504ae7fd8e230256026c04b8ffc82573b8c3498c5f16221344063c65b0cba1894368889b0fda22c40c0805b8afa1a4202bcffb0d26317c588872509a242644d18a4f0cb6197406386d100ae016c49b81f9054a20b435a825f04b211ec025821f045236f412b8a1313f603141be85a306ba1a14077812aa13342647118ee31ff61a4c62f8b1109a2196c32e8aa90da22084458862b0afa1fb4188c1810d21031e7fd869318be2c4432b865b0cba031c1888842a133026c04b89831ffb18943484ffb844e1e547db4fc38a661ac27d2c28b00dd) (ReplayFast.packedGroup 6 0x436c4fb460b84263ce2300c4331011040e081880d005517fe50189e5178e26ba0e8c52f1f8505861c0811a826f023404587be823b1ecc6644103823a040c30586b90e3205843df858d152204dc87441618e32182c2c68a910d7243d409bcadb0fd21d3c363820d226d04760818787023a2a0c305873f0e1e27842c68e4b00561ecc3da8e25033e28a44d1891f0d721c642c98a5f19b6284c183836d04522b2c1a686d9080a461208ec58d0c161cfc387810300561ed43d986b90e32164c4bb8cdb02c21b1c488902d157e1d2c28a859b0c021834042820b041a01bc6a985ff0fda109c0e883cf038e11540ce81370239336e21a85990b36343426780850bd6013c27c8e770b0e1db429f86c703ce43825f3d19f13d91cfe305871902062a4435c802b0f661ed438c87210b1a16645f381610d8e081c88c41618e9e38bc39f87e902c218443074be7802a004c5f38f95042633ca5b1c2111b61229634e869f0682338470785be8207040c38c8a90820700ac38c8ae1114a28940818a7e914b00ac3058ae10b1a336c35c8809084e10944528017002a004c3a78b6299b714643a6874504fa1d3c66d84031011336e3f48611237e456c307830702a60ef25f3c01500263e548694103950e040c50749438a32250a570c4231011258e1838ce4900b14644b141b7836e07040a7460b8e3200ac30588050f0e1c6c53f8ae114492d8e7ca87e895c329d43498fb718da2ae24bfc3912249182e38c860b12fd2b5e1c8833495732f8c507497f805625fc404499385ea11524bfc425084e25de00b91688c17163438c8977100e31dc38d802b0c1625fc4bd8adb0fd125fe1c285ed21e9182e63b880708461104305897b0fd21fac8df90cf07aa18947da89ea92f728a45f18a1292ef023438c802b0f6614644bb896302df01ac2a3816e92ef146401587b30e8925ce5278bc713f5242650c91d11a9a280a474ce1d07aa3f522ffd1bf0bfe18944f548a5a1d61d0e3a389110d8d1c66408802a8c17288c5f18a0c8a13005400b88c0868b1b5c1a287da890745e45454183885e32b404340fb821600fa015c02b1526017e0c1802b14ea120c02f8a891502182c666405f89062a0407d89c3114a27e42848719156618ec02f869311c205943a190550c9628442c98c1b14b923866b58a26890700ac53f802b114a03ec24189f70d262382241c02b0a12229407d89090e9e27dc3498fbd0b1a1d3c4e086b303fa0dd44ae891713362acc0ba87e5149625cc24188e9074a20ec741888d07c1242607d88a5030600ac38c8c7714fe27dc470d14711c2162c8bd48e1a28e292c4cd891712ba2704543837516c61ff238cc169030600ac38c890912ee14544708f8292ef142448490de92e727dc6b58a24921303ec45285090056184431a89089253279c1ba89b0921327dc4e08bc7149523ee16e81eb04a503ee0158a7f0056060c38d87190a12229407d8a87199a164c85640fb81f62c7c02f86390a2a05a42a488e18afe438a07dc0fb11c2176c8bd48e181f60e7402688e11566075447d814e91c305a43fb86930c722b1417a8fb70da6087c252827109f2237c73b85870aca1d2207dc9f712ba245c4cd869309a21e4c3ca88e10bc2176c52590ad14b63e246b18dd90fee1d3c55986b31f7a05d40fe88e9104203ec55448e18f2a1e4c4fb895d122e266c349839d009a134447087f70e9e2acc0ba81d502a203040718a4b0d6607f46e68fbd0cba120c76d48e192ba266c26886110c6a292c47088fb81de37646fa48e1829a053c06081c90b521a2c34884830cba2ae246acab30fed2296284818300561c6c43ac39107f20ccc10285990b360b22317c7f721ee0384559455188063dca284c02b103102ce06280b2876314840f241bd846e41aa0cac5990b36404a0c9c29303d9031e0c98195066900ae40a858d005606f45158a990306294431287ed14a2396453d8a850d2610f449189a707ae2f2c3f48969018e42f423d8317061a3b6218bcbf9103506f6015818314f62a1434983b1037a0c5c2c68a50837b166c0de859920122424270c7671c450c5e54c8a7b1a520c5c85c43b18b1a0f8c18983a500562a640c18a7b150a1a4c49189a714a206f46948a8d087a1acc63e8bed054e18bc77f43178e2a2f1451f41bd8b361664484829319820f2c0de8165107e235213fc2df078d095e00c80ea82fb0e441078270812b21a4439827f17a900ae40a802a80af0e142f68cdb220900ae0c180570e2a095c0be8593218a431c63b802b132625544878a3514fa1d443598bfb074e31f45f68189062e2b82015c3b1170213842578c9d01de2c4404a8c0f16e220047208ad7043e100c0158a0c89c3333452c43b1999a28da1d3c75d0d660c8615387ea82fb16340be4095813602544c384af09bd088e20b8ffa82fb1c9412b818300ae1c5411183b106420e9c39283b10d2605f45148d6b13f505f63928551170213844a2898311fe28644f5830107aa3b8c6218e971002389c6bd8869030e05f419481f5059513863498b8109022bc40138ee3178a138462f88010eba14246de89e68aa323ec4a0897f142e28b44f48ee31d2e11dc72b43b19326243c51a8a71148e2a0c4f98e9908ee1ff440082d31f462f2c45287970ab6154463f43218e2a0c841d3ca331786164c52a43218e4a1c543498321123e)))) (q (q (ReplayFast.packedGroup 6 0x203c52587dd00be388c80490c3150a01cc7bc50c38fba017c711900903ca45343ee805f2186100c8a989fd142a278c1b2c2ff06ca2b2a8a9c4031ef1388e7119152a29b453489e51538eda145487a90e2a29b1c345ce4e238eda388a89ec8131521431e1d08db4a187105c1c485990b362db41ac803f19b2430c843c3e71c5d3f567ea8a9089c30a4c86390870f3e00540b583cb09c23da2863c7a10522421a7f0c777195d3ef610681929eeb01a410a8aea9ea70e6c7694f278e1a44f2769cf691ed60cd410a80e100dd05a636381690d813a9e30283c89903260473f8c811e3938ce75382969bef12c47ba425f905a2f2c02581f704bd345e0e6868a8307060c0b68f26933f05ac4bad13323b11d0e2f2871712e9060e3da82910306146c3a645fd9d3a431a1f9c8010ffa100c3c38cac832b03fc8c2405f832a345c54b8a270bfa27e484e805f133e1d0c40a83f322a91d0e5268a951a3618943a1499f949a2a0453b8e3314ba379c4b0899f123620046b183ac9a2f06543364d1582062e763128b9c99930e447f348498e1e3f9a3a1ca110e0b0df48b1466d90222a3a0cac5fd1da61f644098195148e19b45418ed91e222fd453884710e9e1afc3828a7e832b204c6a585fd1da633244078817032a21245124195901e065468b88131a2a1a6c8e38fe121de29643f4874f1ea6438c3a18aa70e8e14544888df69f3308548ed4ed3a18a332440b8a25101e205c7cc8849832a192c5498fbd229a21247699154a29b0e546464f99901e06543258f9914c2346c5024f99901e205c7cc4fe1a29a2a4a7ccd14d22a5332640b89f691c3356487447f384263e622fed1c3144e2a045268fe111c21a4c34d8a771512332468a91930ed620547a990e30bfa1fca664c313101a332454a48e1a38623828e3c69314e9470e40991c3238b205c51251c3902e292c6f18a90a37b2f1c4e351a58026005c8d248498bca013438b8d470d06070c0dc884891af004c00b801511ad469600a892ea33f15042c351978c221fb2892c2f5042236727f0c195149a289c540810306264494349869b14ee2a248c987e5101a1dac8bb8fe11c921afc24b8211158a437a8c9cde3152944960ca88e09fc32a548928a76906b1e4441a4f798ff243ca646c5931919173e21985ce958f07145634f2987ee3f821f6c3ed1ef138866b78e20982f35bc60b4e579ade3ca26b4c03b1ad1335e1be8cd690f30df472b4099813221e22e7c7b90b9d2b1e0458ac69a9319dc6a44fe584523f92691c3131a452ed62108bb4989b31346a9517b80da465a45ec089117933560368cd4a0eb007483a507d8d3641f20c1c7b5030505f617a817c9fd316ec0184fcf8a8e3fa26ddc2491b753d661be8bac9eaf023c7e74d0f83663d5a48cc5cb1a1d119e233891885770aec7ac4d9d873a36728bbc76b0d811e363fe86cd0fb508be3c6822f168945ce32b8ccca2d302a4165419590260652892c76b0d7e449436043f38ed60fcc360516598ee1f6a8abc59915d125ae252896aa1d7296c4e090ad1afd40968d28a0a956b2ad452041958b26065266bc213235a112c13d4933a27e084c40ec27b04ee0bbc12941958206335c0ca8395227e20742cd8599126520760818cd7032a205c1ca881d22ae43ac0418c0d0f0e451c58a8599203e12748125163987e42f28abc817229a20760818cd7032a0e54407881d227f08347b34195902e2a4440b89f719ae44fc4078817032a020c85f8a250206166c621859915d2081c7ca4195902e27dc0ca8a19237e45065e389b0832b44fc4078389032a392289fd13f1452297c509880f172e2a6289fc817101e44fc50d914d145544fe89f8817101e45048a6c65722e145065288de313f944fe8778c4313d944f61cc8fe6a277036419a5131841a2ba2892d113223345dc488874aa1d70e0c646402186e2008266bc80f102e335c1ca839f217d335e66b90c5902e29fa66bccd7218a29e44fd869321c335ac51450c5902e335c5258f398c4a44da66bc593102e28945498cd7191a3ce266bc81715263ef40818cd69bfb0adc0374c8d8b3616646fe8e83191903ae05b818d01d543064f18d83139542f656a83349f1306642cb80ea9c1f392451041038206204c7c48e0f14fd3e26081880f1f1141ae1ad810d23853e267078f89020643042c6906b218a42f2869cadb223d431608187171c1e164c56d90c4a1970b8c12950c9811a458a4b9c9731389431e2a38784a18b3ef45288a7b159a28fa85ecf891c1e42fa7c4c58d1f1142e68b98a7aa11309347494f899f1241ae40781029f13164c0818f890e16383c52d90ad2149411679c8a249f13164c7c45013a306254a7fdc481147d3e267078f8915213f566058a4a8a13004c2844f898206383c7c48fc3901e2a4a7c4ce0f02063ef438b8a251da63e227dec7f914b628e47d4d0ad17853e2653a8f3907063ed45434ed39da63ce27c1d0b11a36282279cc7f91db742b46934ed3872a166c2cc801f1da62f740f38dfc9da716642cd83951a1a395c28c87f914b643cc60684030f0e40647494e8383ce010273bcb9713a5395e82690e69c1f205c0814df5a2ae28626e6ca610f1229626dfcf9b13f936f61e18a7a99e729243c48a508e330d944fc41038e32040c5474cdb81f20dac1a64cc98c4a44ea3bec77d04161b1a39fca7f150e) (q (ReplayFast.packedGroup 6 0x3cec00a88e180263bea337c037020118263808ec089a7134c0c1866f0b1a10944068609206a297c5f3837d11c140d68f482bf0c963b74699c80d237918263378d3723d2134c0c18609101a192c15f8d331dbb189463a85a30b7e170473186890d16153481a4d3393462a0c48f8a2914260c1c0cac7db0d3e16fc0ca85c08c1320443378a5b09a61ed432585bf094a34cc87444d3902219bc52d881109a6163415f864b0c1220344ae8a8715b62a4453f869b18ea168c58285c1206a1a2a3dccab9144918262c68a4a89a719bc4088a5b23d2182426987b9102219d4339864b0b8216fc07784a5200e47dc40684250dea201c76e90270fd13b768f78edd165225ea269d1e9101a2044337864b09a547a62c68cb28c13109430444d3952218942698f10a06b06840918c48a00f1c0c81a44d39472134c80346098c1247a2902c2971d3d480e3c08e54a32310cc8c85201871601348e6510794be27144fd8a1306ea441a8ffc4251011403e387900ea3fb271477389b0a2eb2a0c4f98ee714413c4e8ba8f13135947ee37a91e29a070e746815115a22a28828f9c52f0a521a228f7ca8b0d2a29e26d8c2151b6147561c0835aa37b204454842f785ee083c13d4c198aea3062105c20b0d814696072833aa2af0bdc13d82b90fad446e1cb8fe6a22b27cc1ea8a82a16f29e44fd8ed113c10af6213899484c70bd422a8263057942362128fc698d3074c6345061951229dc3a88a94a0a308fc8315035847e1ba27afc46b0dc93cee3398675002d3b063d88f3a8997132c8fb4ae995d2363410b806d09390e36120838d20a13a7681a89529bfb1d3c35f88069a6b10c43034d13901e127a5dbc39b129525d62178fc68e231edc26286e48ce30924374449f902e127a303c08b1c6515b65db8014893f127c2b6816b038a25d424f856d038a05ac338808b00e638cc045808d0f82007469a8ec10e2115b624f80730ada16642cd85931a263a74341456d9026127c039856d0de616642cd85930c12181c7af84cd03d637f41e5456d893e01cc2b691150bfa3d1485b456d8ada15c437250078b7e296a7afc015051a0f342fe82e70dfe132c6994e339c660f3216dc2db05ae1b9a7a2c2dd05c21b9a77bd1bd14a13a9e14587690e8d34d600e80190116106c3e08f44893f205c24f45498dc61f5a24fc549093e100c0398d3510263a7475386f321a53a9e0398e9d011e02348f881e721a601cc8ab86c5200e11c43c387ff21193a7628c87af15c935e62b58567182934d687a8549893e152420d8ef68a9301cc2a488130b32166c2c980851af1259e2cc859b09d117f68fb898915be1b9a2c4c2e70f81127e40b849e89d3010402186ea893f164c03988130b36127c27485890bfa37f430183c68c9313047ee4589811e3a7437991f10b12475436086bf03ce150c14b86488b131ebc6568d7d098a259a274c49f00e6204c74e859b20c247542748589003a34d437f84cb1bfa3d141e282e10f8134d603987110f820b847af4589a0c201cc2a4c59b0b32181a274c6f30d821afc8fd84650a86010c8048cf6893f01cc2cd881309d247f42cc86070b1234d43078165093e1bfc8f88dfd19b1127e409877f093e37f466c83c5050e01bc2a485650ac21bba6feca91079e46ca69ac08f0ad647d42878567182a1c048048ab70ddd16262cc859b00e61bcc8f88e8319b247cc3628497201113a6409859b00e6166483086071d4e1dfc2c486ff23f61c4437187c105b634d417091e9078a18341f1900907ca13a410e839f04f1162640990611d4e1dfc2cc859b0b12132c6fe4ea780e616642cd90610c0e1bcc8f790c71d4e43aa2ffd15b0bfd3fde7fb8a48a0c3204c2cd8073133e46946bcc59900e643a402189671af241827fbcbf5151535e688d86f31fed17f66638d790bf947f62cd87af0b3232b404451fb8dd61b9417287c09bfb01cc303849f1e8a1f048f491e71a6a059430683c50a9237f28d2ccad0f620052830d061230d3fde26591870f62469446b8e251e361422388c6e7048a07ac3888ff69d4f1bfc78382471d4d3d16377918703d61c42753cca106b21f041c78f449af318e46bc8ac50c762acc1458ea6a3f3295453d90b10b7d47de3758d930dc947be26591ef15d147d62b585670dc947ce2cd85991d06455a8f8c6e70ade1baa8f7ce830dd547b653f8a8723d71a6c39c51e9879a479e2cd828d0b32021a8f2c28b1c5e1d2a585c2ff1615468e2cc90f5007e468a8f1c6c505721afa8f0c3a319cd476603580690f0933ce6798a469583244c4ac89971581475e4858951131e2b028eac5470f05473617891c9847a09e213fc27f0795008652789c513f629e44f080211479471e3a889f4a387045c73f51b38fda1fac2418751219d464e27f84fd0a7a161a8c2c71721870e8c5a94e4d885239325d2c111174901ce2c980729d4f3a9c64d40739b02205c0394e23949644842d1407380e6292c1ca87dd00be0f8c19a80c1181644f2039c80f00e6204c5258a910fba017c7118625218627cc5388a0b05fe3b62861ca0f14ea33a44fb4e2387122db40778dd915253426077892480e7205c4078a4b10261f7402f80731a1208341ca83e3066a388c861914d8182302a861ca83153242cc6668a8a9c470f8c71181e50806106c20c90f516a2413a039c817101e01cc8d98a9280e7) (ReplayFast.packedGroup 6 0x13f425c84bb1cfe047c17791c88acb0074102913f174e00545f384bf1c010d5e8c1848b203601bc17a8356820f04ec1ce804d0e063d340838e7f0982313427f80d90aca2dac5b3811e820f1c0c1ce804d1e4a04ec08381c103a6021462084bd01c213fc27e853d1327406c4c9806e82770e7402685e10bb62ea43818f25191a023409d83cf07f234ca646c04d073a2ea43818f4d1a2a04e42ed85e10bca39fc2608c8d203634dc7a3833a9a6f1c0c7a68e7f098234dc5dd811f00362eb425084fb0b022062646cba90e0601346468f389e9b08fc17782789a6703bc08380850b3234ca09dc13917521c0c1ce804d1e4a04ec19d89891cfe041c0e0808508aa12f47a3c2610dd53ce62608e698afe13ea646cba90e060e740268f25191934de891849718a134562f08d37079e0fe408188111a2a2a4271eca690872296a69bc13921ed2ea61ce813917520cd2402ca4f14be29b4309864d10092ea65d481030bb6178407783cf07f234ce68a8a5f087229b268accf10fd9331e53f87eb1f6e29e2305c60b0e1e24ca5d4c0ef0bb6331c09d839d009a0bec38a8d991b3a079c1ab8ba9203532ce1ce8bac9753176c077804d198e1c542c18ba91965331e52d90ad0b8132ce10284fb191b122c05ec0bd007d320e678861314d90d5e4c4827908aa0d5c1294989811e022c177827913121152626c39d009a310427f84fd03aa14f4614d01b20ca01ba5d4c39d009a30a408584bf0976043c01f8ba91cfd30a61ce804d185209e46ce81e715a63434084823d1cfe12e45f34ad384a6023c0458ad29853129407782fb0b86296a5f3c03f023e081411c827695a7133c00d811e957b070421b499f820e25ee0e98cca92d732941208daa92870dd41828c2892133e4c34a8e3c91b71bd435f48058b42198c344847112d51eae055818515791de61ca8d448cdb27fc77389e48c03087c37445ff8cb229820d1c1a303420d2a269ca511ff629ea217c42f149912ce3da8600857b1bdc752422b8eae1d6441b4183802e004c00a88da82df44fc4b34103901e164c08141618ef21f5a09bc6f10dc9047619e903e8207163409b81610206293402f822b198e1d3c4068bf51529040e09b822b1ea2108c269813702c2203411587b303063d44221844102de040c20185190b1a0af42598943023a1d343a7891113523f4c139913f1aa645d436284711e222422259c13702c22034115816f0f663d44220844310220af428c8a7f096618946eb87e88967163450c899f14050af6269810303061ecc7a884030a322a0c5148a13060e44e44f089430e9a24444d4827282df134c09b8161101a08ac28c87b3011a16340c18cd3198e204420189430e9a1d3c0b78441087e111448889a91fa6201403786e71f56418c00c8c4d0bce014c08f9017029e320c54885ff17ce2b3c8fe89ac8457163409b8161101a08ac8de84d3030632cc15e8d14845720340b081370b1a060c26987ab0cda108c40888090f0e296c53f8a4b0cea37dc59a8a2509662a443128f111cb2372c62187ed0fd20f5c4bb8531104201745e5819f1552227c11589f1090e2b4c594422b8d263edc11583168f5725ec0b088110f5629fa4cfc963148925ee09b818309a60af666987ad05791cfe0f5824a8cdb334c3d684351329058620e84d30b3604dc4cf81831ea2202400b80150f3a007a09bc66d101a05844bd81370b1a20445128a4b0e7e46f2630c37d01251cfe81387050e7d04de4bd816109a620442118809026e20342cd8c6114fe134c0c188090f7e087c3c3858d230243d46f58cd898c3108c7a38c0092f734dc0b084d318c2040c406858d102225ea640cd9d03ce094a4bdca4b144a25ec50787b9204e266c543895d122e39a490387e90b421d3c9048f5a92f725ec5414c618b1a2034659859b030646f44088625083a163473483e315620f140b2819b1e9a083410a829682c316340c184d3102247a46998c6108462b843db8c81144a378c4fb837d191a0582640c33d241a3202630cd3323d220444068c611e72283c52d902713362a1c512895d122e483c903836d06de277488d89c0a40f0c1c3ed86a10d461fb43f48e590cb20f5c3ab9034a2371bdc88d4f3990223ce28b3ca0506d227b2630cd3323d2134c408818318c2166c3db921307c6481c00b9166a4272044734ce69150d4846507836913ed39a631285a3004a27dc3f486751b96283c17f8dc701a21d5c3ac87db106e1a84734520f900e2fd239bc6950e6d4836211816b240e38cc1238c8ea4171bdc7f35035906e2f2c411903501fa3a12846c15d077532368468c8ca41311c410986c8a40f05ac21883c68f7331dc3dc51ff855e0a5a32ac213072e0cca259c4b30ca90586009898102c147561209062a11b04348ea50358da2206c07e88f08cab19542df4f3b860e2aea33ac03b006e19ce2e18948885f28ec2408a768307060c2c98d3683072044269842f09a619d40c185bb0ce628924bdca8b0d3625ea780c3071db11eae53a86930f7110be3da91fe8307134c21781830f5620220c1c80d0cea060c8f48a8714fe2cd41d2899b1522409c57d87ed0b461fa477583190eae3ffa77dca8715222fdc53a4ab995d6084403746598cb23c0233ac4d3211919ce5438a7f0d36022c0478ab90e7e18042198d930b3605861ac816106c1134e33a867309a6))) (q (ReplayFast.packedGroup 6 0x17840a380b901d9041e026804105f60e7483d8d9d0476041c037821b027e3a0c25e848f09f61f3c46d413f873a035c4cf410780d601b42c1821b092e1e042a484fa80830e740268107100a04fc3818f4d1e4a0514037817d05f641ec6ce820f1302074c0a380d9008212f4741420f8b063ce43d285450fad05f6083839d02fa0364665844d073a44ec0bec805028a01bc09f839d009a1c0c7928f4d020e007c21d897b018205f20dec427103105f609d85e11faa20140a2806f027e0e7402687031e4a0cbc65980d9059212f424584fa828b04fc3818682827f201409d85db0bc21794083839d009a06f41fc881504c21c3c0a28c2900de036409f820f02fa0d5c4c991ad219505161ce8bad07f20e7409f814505de2de422a82e705be10647ed87b8828b03641ab82c9027e15941fc839d09de094c0a2880d0cf614f45c3827102e6110c0e3453d901a02343e1826d08aa106c3dc8ab3094f144c3a2414581b20d5c09f806d07f20e740b8814504da115406083f9101a10dc02291d3094e18ba277d13504ce2c72130c1bd100a04ec2f0804d04c20bd40378cb301b20d5c164832f091611b427d4261837a0e745d688051b3a083c0378205073a013413c81bd07f204ec06c813f1d062624130843a865f0fe429f85410fed06f61ce81bd01820cbc19a44b9949e297c5368613173110ee2458017097239a2197c1bd0182041c1ce844d199506f61ce8849020e01341ce81bd0392051c06c813b0bc20cbc2528fd5100a0e7417d87151b3201046ce801d1d050cbe0de813b0bc2176c197810308d629043318a42865f176c2f0839d09de087c19782fb1b310cbe5258a5b0b461a142df41bd8276176c2f0839d009a06f4252832f0c1610ec17d8d99043e2044277c4ef148a2dc452344ef8b4647e45b89120887710ec0818a4b14b6168c2df862521650cbe09d81bd09ca13bc25285db0bc217941ce804d01b204fc2b98a9b0a7a081419780430972005c130827905f610ec081881884c3098432282528a7b176c2f0839d009a09dc6ce821f05f610ec0818e2316e247e20dec13b103a0364402867d037a023c2ed85e10bca041c1ce804d0a7a16f413c82991b3a079c5b9804110312076402867d037a023c09d85db0bc21794083839d199614f42de8299088a2ca2402c107073a03840ea8cca8cfb041c026839d03a6051c045813b0bb617842f2853d0b7a367414c832f0c8b108463445bd85f63f5214cc39d009a320413c41bd8276176c2f08299037914f62b2843a8533166c21d41bd809a0e740de813b0bca0a6429e8565008225dc2b9c107009a0e740a382ef13120cbc6ce453d8276176c2f0843a80830e7402682f7008201ba14cc04d073a06f409d85db0bc204fc6148299087715cc2358d5c853317942b2804121d225da020c39d009a0bec2c18d9909f6122c020413b820e0e74026814d0532340c06080e501b207240e9813b087616f40de867d100a207432280730aca14f240ec8050b7a041c68181d3009a0e740a680e50e06446c7a680171c011916322853d9d5213f48c9853d05ee01ba402c107009a0e740a680d91a06074c2de81bd08da010a33ec5d10976466a2dec43b020e2e84402804d073a041c0a680d901ca030414c85bd00e6159433e881d05ea01bc2bf850108e2467240ec805020e01341ce814d01ca01cc2b282791b3a079c87a48058532013438184c109fe15fc0378683841e0bd46ce45bd8276041c68181c9009a0e740a680d901ca030432285bd0cfb0e7402682fb0b0209e46ce84ff03ce12e402046458e2a16f671e857308d6290452185bd0cc510ee09d81071a060724026839d029a0394060864b0876351c38187170aca15ce235868b19e2293a21dc1071a06074c026839d029a036425181bd0c8a01341ce81071a06074c0de84a30ae610ea0dec205037a005221dc04d073a041c0a680d901ca01045818bdf087624cc70045738b2a128e33e81030d0504ee09d8107009a0e740a680d901ca0a641ab846d059104ee026839d020e053406c80e505320d5c16483f902762334037413b891613f427c87150afe467c29f87f6820f04ec402858b02160a6408383570b2a00fa083c107100a042c1ce84a289cf043c088810b073a165401f8205037a3a2c21b44a38b2a10fc69f803e85330e74070823383aa3102083c805021e042c09d839d009a041c2ca803f040a06f473f84bf09f215fc8974107900a043c088810b020e0e7402682330266075414c8e7f1852122c01f820503790a660478ff1003a122c129817d00dd08ce402858b04661c3c5de84e709461c5c083810f0e2a04ec1ce804d188203844c9806d0916460c10281bd1cfe206433b90390ae63a2c199880705321e1c1e781ed043e331a402c10704661c5c2b2871501de38f22b2c103005511ae64185a286af08141fc90948467041c09d839d009a1594046810f021a074c499823306ae0074702435782760e742b281d318820384119810f020e04340268933011a3aa40dd81c123060d5c40e84fd041e0cbc235806f16fe14fc2a091b5078e44643fb880519e2066a2b2c10702760e740268565188231345698e7f097e12e45f380190212094c229827895a704ec6268107073a01341778d9d04f2081411e85cd15a51596083813b073a013407280d901c204cc2b2918306ae) (q (ReplayFast.packedGroup 6 0xdb4114834705921f6417f830706160c246138e1d11761e545d88ecb0692208c421841101ea0d3a1a4c275059200ac70682290fb21b5c2588d328593345c63d802b1c1a2384827827506da005c00a8013112e21fc01987db2272103c1648d32868f2e043c985590db10b2678b89031bce210a13ac01700260054495802b1c1a23848278e7f130221e470e8d2903cb348c45d418386da08a46a68405080e0c1c32f895b17c500f6114836d0daa1f641a68349035a1a7436c8e4b068e03e407e8ce11036398428f402b802e005400988e1209e00ac32b8651198d00ae00b80150026079401588bb162e23041f181831a2e238482782c91c4a23a478e8391100232342018d4503ae2dfc40c402b9a2e23848278013002e00540f288e91e3a0e4401e8981155e10243c38b2b117226540158b2112ed060e68b8c7b11c2413c0098017002a07941648e2511d23c741c8803d0082235c1d888bb155e102413a87870cfe2cac0c185091172265469086b912650ec60f2804111ae004c00b80150592389458b8bb11966230213acaaf0f0e1e244ca899c83cb345c63d8017002a004c70e81e506d223a449541e59c3a005c00a8013091622e44748f1d03ca09d41e78b0b1e0509d670e81e504ea005c009801511c2413c2459093117109d6470904f002a005c009804313021e1c13a81830f1226744bb86fd0dd109d668b88e1209e23a478e82ff1a02005c00980150916112445d88b91e0a010c44b803d10fe00cc4c08bd1080625dc17d88dd102a26740158e250f2609d468386d103de0c8c1ed83b117952f465678ff488930bfc7828017002a004c44b8033155e360c2048bd11a9a1e1c6808b571552265442d8869133a385447c822d077a328c14e828083cb38744748f1d05fe004c00a8017007a39fc4c08ecb03ca0e741e78323064a07bc06082710892051a474c8e1209e005c00a801311d244120f2c015002e004c0f28921990624820f2c8e1209e0794474c40319950796470904f1c3a005c00a8013112e00cc8828f1d05fe3c5c0f288bb11d231bc5578409172e0c940548f2c83cb3b2c1ce8017002a004c01e8981078a079414b82f5055e09c2637c017002a004c45d88e91945079600a80170026441478e8e1d091622e4470904f03ca148428a8017002a004c2c682ff1e2e341c44b887f006624bc7ca8bf50fda1d3c1ed874511361e1c637448b91c2413c00b8015002600f40198e7f0bde194459586810ffa100c16991051e3a0bfc78b8d1b1176122c765839d1a8224841f483c71a1e05c40c681469a83194430b8d071a6f370c624868a89170bfc78b8b2b0ca21ff41698787002a005c0098043112e21fc0198e7f1b423c7c245892f207a17444ca85d3133a235c73e8d910da225dc5e588151c4a2e3e30b8b8e91c3005400b88e09a67162c81e48dd8dfa2372694c41706c1345e00a801700263b3a68ac6f50dd1332e00b801500262d445958cc791ea40f2469c017002621e233fc015002e004c65988d3198e225c43f803319fe19fc314862b155201f441088cf0eba1fac1538aef1f261e5a469c85311a5331e3c988d3933a234c4bb467f99fe005400b8013196621fc01987e90fda25dc15588d3133a214c33f8e569967004c00a8017125e3e5456648d38b16004c00b8015008639fc4c0903d16a2303420187870dd21bec37e88d71c1a3bc46068b5105a6195c3f28013002a005c44b887f0066346c67f88bb195e3a643ae81f91c3a1fac3f48bb1054634f44694caf918a31d4728889b1c621b42646c013002a005c44b887f006624bc7ca880119fe103c63a8bf50fda370c8454c83902a25da640c4c308d23802626ca510c4a2a62085c10f021615b401f4c41819a168a61ac3951d262ca41238a9a97cf290c5dec2ef15992ea640b8a68974f35f45d0cfd90dd52e66027850089d32a7c26382410dee47c48ea8fcd09d232847e591c296f3030407285a314a12dae0818473902229a216fc98b0206269a15bcf2f0fd2168415581850a622f2c414805d10a2227c463847316d6034c18c82b705be1f6a5b5c00701563b6424344738b4214c424084730ebe0adc06980ab01521f6c396901c856f16842988dc7056e206a2aac007015240742fa85550a152d9e32b864d142a040c5034b1d900a040c3dc4b039ebe47d47c04ad394be185c5294a9b92a602d474e499f8ad205f24c9c5990b3613a411d86ce92f7456c50948d3938a185c4dc85990b36234a466c01d0d9d20766a08a12900b34a454c47b994c629b43a88a668d072d54529467d8b4a191651e848114f118be3e28136847b08f4030460b8ca2281a2ded15900dd15ce08890d88a9330d42228d888a7b085403744ef83ce1b3a25ac2411605122e30c8d16871b116425a432f8b2a3a0c19942ef99e229b43098a4e85bf3b34350875e856f3a541818e450ebd098e3268a7f17861d0c51c421b871e193410d874314722f0c53f870112d509861c78eb50bc625f43f18267191d086e1c7821b003200741308eb501ca0cdc7418c8e84c316ec2f7859c84371a9c4098a910c2e0e3c4a980c101ca083e2d18a4a836f1c041c6417d8386128a080c82b114e17042df8101000e12da0a2cb6b153e108456f413f80de2d046574107809a0e747a6804105f641ec6ce898103a6041c03482b9055e0adc13181b70382) (ReplayFast.packedGroup 6 0x7489842278212089c0424ccb81c20e0419a4ab5956a170a663c0dd010932ce2718da8991b03bc3894c838a7a0cca380c701218531ee1bf8dab208531be1c59068988f2a643768a6e8b57081c36285ab073e1f8a613c01d00323a0c36f86c098171e7c3d0801297cf3bdc4fe456f8032304c783856f0f8111e61a0847910412f46320819c97671d1c2b5874a96ab1ebc6684b478b2a164c29dc7470e9a14ec28e477f8b2e1dfa590c5bf0b8619345aa40e988820e5422383a101d20f1a585c38516d92b7e2f1839b01ca053254fc5e307421f8a4cec61314dd26561cf8b3712ce2c5c4fb497797ce298a4b3ca3912b72b3453a492f88d22eca495c679002524861e391dd032201ba48ac383227e084c0eb8f4316fa171c08d41d787063d0c04581c12111031e06381d6920b3a342d08fa3019a031479a48f585260f2a474c79508161ffa470c427084a00aa46ec5910b1e021446bc499201d1ec636086bf042a126c03747858026092c266467d85720862273d1bb152506f683384c900260f8c20d8167078d04e609c81bd0e82139c3b6806d00d642d47e0890489cf06f405a83910666371415c878486af1fa454c41bd816a1d3c1e781bc84d329ec3288a62837b1fac5484139837a0f3c3a08041016a04e4717826884db3c2c48542698e9e09a43f5835684d31d3c13480c11e7e28f453c8dc103de45f2134c7eb149d099e5488a691d1a292a0dec39115ae03640de8d3f010906f62368391037a1ebc1338332837b02d413686e50dde1c0411f8269037a004a1abc67d149d09b656b8741016a04e4717874f0f0e1eb43d8801307220ccc0e980d900820e440f78205010a1664136845508060d5c273426d84da3d1a3b9c41b0789099e37282670ddd199e20d801289cf28f453c8dc1149d0d5e3ff8a6f04df29442698eba827301ac03483f701c242043c240b5816a205409c87710ee6476a09cc39107f20cd440680b500821d0407080d906ae021433381390b2a264c2368d4f0dd608fc094803321d904e63a080b501c203641ab80850b2a1d041fc8813016a0e4440680e101b20d5c09c80850cce16641998d4f04da115468783c721d909a611f826918d2004a09cc0d9010a199c1c88445066601041c8826f0272053c2ca85e682730e4409c81c109ce311a333d03b208622f408880ef080643d433348d3952e29743898a6a8ccf353c53488010ccd21d64e3836f142902d605a859707f20e4419982050eff165404240b58efe40ec8218f59016a24523bfc80d0e820fe41c88875066a0304075877e8b37166c2cc80848eff353c3bf880108062d1c8858df50812168c3098a069177283c44bc36f13811dfe4e38a15183629823a0c3910b221d041fc889706651d0604485450b2231441c888bb010e08ec102897d03da23043bf87410dce1c0c0288ef891831bf417d8272917b413482148bb872222e619a833301be225e10280878b1e0216042808681130e446a2901b0b79021e0448087002521fe40a8a9910fe1d3c37e8e7b04761bb44b38a6e9123134c850487f8dfa0bec29a8879142a1e6c3eb86e5094a15842c281071bbe271c5ec8a608a6b1e6c3b387d70a6a1d1243cc2410dfa39ea396c7a70f4a004a36cc4c11a591b3e3fe8a968cff0ab417e46678872298232fca1b060e28122acc3811b11147e1a48e568a131e8c6ef44e983ce092a065c1f5000a032c19181851ae511661a084590b49122e4d4874c889347542748241153e2b7c0e0835c87631cb42f9434f806e00e404f893886931ff41698800868f1c3c5bb42c9942a2d6c50242c5886a004a13ac3830669089e23486be80670fbc8068f72802f351c8c940158d9e11b43754013802a004c00b801f0066204482741e58eae1fa2021c327064606141558ec2806700cc3c38013002e0054015899d0086461a07ad1f30b4100ce01987fc8057005400b801300562482019c8e1209e005c00a801318aa195c663402b91c2413c0158e0d1a2e31ec00b8015002600cc45d81e51dc2234c4954033844e005400b801301ea24bc68b8c7b0056383443f8033058a09d41b6822922720d3c3ec8d65068a116478842c5802a005c0098e7f13020d24470904f058a1ff43ca8015002e004c44b887f059217041a181948593345c63d802b1c1a0b1400b8015002608a41b683a5044e03d481e82c900563834470904f002a005c0098be504521b5c3fe87951702225c43f80330fb6359422f8d5711e90b26497887f00661f6434f869d069a208c0538e8d11e90b161138015002e004c07a892f1a2e31ec0158e0d11c2413c43f80330ff6392c13a836d0452309c3ec869d069a208c0538c0a84eb005c00a80131cfe26041a44227802a005c00980f5125e345c63d802b1c1a2384827889710fe00cc73f8981059238741b9847703ca0e9413a83b10ffa06c41a38227081e0b14495825920da07dc76588370c5a2f1a1a3c8911086104c1148346876323848278015002e004c16481e504ea225c0198e7f13021e4c3ca884308220d26694892a83cb38740158e0d002e005400981e4859309d4470904f0056383400b80150026225c0198403117a3c74114840f08220d1c421427591c2413c00b80150026225c01987ff10022d5c3ca88430cd6199c66340f59a2e31ec0158e0d11c2413c00b80150026225c43f803304ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88e2c68d12833338bc0b2859b210e23d200fc22313ee06641fc833303de2eb406087d9055a292c2d1861314d21fdc3a786b314ea08345a080dd0b32007a156c22313ee0fe45d680e703320ccc0f787d90fee1d3c5a086b314e9066611189f707f20ccc0f78bad0fca1f644ae89170c2206645128307061e0c3450782ad0c7a324431a80df21ca0a6c10a8a69003e29d422b880d10462a4c35986b5118619442988f8d0ec10ab6525822313ee2eb43088ad483331844060820f00670664648863501be0abc019422386020bfc5128a0f07d2105c4728ef502a6203454982230c220acc1568455039232fc6c490ad0d150ace3088ac514d219442fa42238602289417f8a0f101a2a4c4728153082e3bd41f483050606257448b87f705661c943b88ab304463304148815f02c629a404280130ca2115c2a58823115a0f4e2fd83d30a150ace159874f04fa0bfc5078d73228e47b21d1c5bb0c9a0e8c85647e1a0be41e23e1c99b12ba312470347338b7e168434586891d56073c2a6885f114212da35cc3491db903fe1b6803d1fca2fac07f87d9120637a468088428743283c1cdc3870b760e6c549810314d238f40778b6d16e628944fb8e17101a2a421cdc657070e2f345b68b8523550e665c48f9e865f06040c4868a837328e453f85bb0eca29a40818fa88107204c0dc808300e629a45258a910c3a04844cd895d122e0ade15b85a2827708343bf4083865e06e453f85e3010628e41d087e302761ae4534876503e10cbe1cd813b0732020c02981b90b220cbc2f18a39153e1f84407873301c6162c53f8a0f13ba08a452d84af22fe38bc363893f196a1d1a399c58b1e450e8e0818a6887370e8c2f18ce702750e66197808301ca047c2c8858f0732007a08fc05315be0e6c2f18c3b036a16442c5811e865f178c04181b9071e1f8c2c8832f13ee0394380858f003e08341cc871c865f0c4c3e185910bc60e3c3f181b9101e2a4c09d870d2356105c1ac821f21520cbc71789210e651f0e40785e3071e1f8c09d81b90106162c52d86b914d22a4c33090aa8e030394894413b82762a7a130c5e30fc504ee04181b90e3a203c549813b0b1a2ec45348a2504c21944693413b827627dc53a81b9043733a453f413b810606e438e880f15260e84507858b0b22163c52d808516a2100c2f640838372020c7258a688107020c8638a74810704ec0dc8a7f010633a4507413b874217944078a9313ee04ec0418a0f128e194468d8a2507c63ca42f7821b115644ec1f183cb0ee605c2131c1e7049d086e745916e81070e840dc808314ea203c13189f70e86086c52d849f82222f7c6c48b3d1e85098e131831307422a4c24f90bf16da03bc6ec8a5a893f0e840888b6d217d098e0dc9015101e127c131432f871e06e42c7808505262ecc3a387c3217635620dcc3a110260cbc2f18e23129e014c60e81b9101e42b434581c90e0130765488b538c2e252e2c68a688e0306e440790ad183a296a36ec07700f21e5a197c8131522292c788832f14ea12046c38a38865f204c5258a910de62e72135ca4b14d22a4430b899b12ba245c15b846a83730e842c58a4b0efe165c2ee894b166629d40dc810f0b9a09ac37781e703d62d4c1978337032e2b0c543881317ee2a42135c58b14962ccc82488131df506e64a5858b0bba2ccc38080530fc6165c86c814d029e038473481b90ba2132436e844d088a074c229826b002622ac17441b98b2606e4266880f0d0139a62cb844d065d2e6e1c7811117361dfa730c3f708a92b6e2618c130efd127e24f91851496164c53486130bba47844b3449f8626292c4e0881315222b6c6d08a69093e44da131c26314b5395e6d08a4a9c9716340394e258e5a1ba25b3cb67140938762c68e1c9c47178c1d18f209c3b205c40990d2953b201c5fa8a4a87330e6454e4e0d898e1b92671c2e304a12d4e70e858b0b26204c1d08b5319c629fc3798e2299c7164c409858b0b2a1dfc6718e0d1c47292c177896699c7387440785730d960e845a985930b1617742cb877f00a61c7486c810f217e338c12880131c461b2c8bf4e23852607b435d8bb28ae738743bf838f0ae62e9402945738bba162c2cb838f0ae538762c588171496164c2c5881713ee38744dc8bc710260bba70ec81713ee36844e04e0d8e1a41ca671c28d08320f347f583c4968f1dfc6718b469c0b1ecc3da80129b8b165c2ca85c90cf246526bbcd77149126764ce8a509b8315a43a24da981021dfa6bbc9bf14ce36844fa4c659b7a3192645cc8b002518066fa8a5082271294300403f822600fa1f7c3ef1e620f2c05b818d0065357e3838fe08213277408489cd10223922688cd77087104266a9841706c627241ba89ab1b12274c08489d511924082084c9c906ea26ac6a98363020639244e684171a2204241ad4d118206278c6a989c91c92273420b836306ea26ac6c489d30cae357c82a83c502d634444ed8da91ae60a1c8d14da98206278c66689d89ae713d41ac8247052d357e0818e49139a0f3c1f489e10b1a34fa6aec44b0fad35064ed875113ad34fe79989d09a67124c36349218a8e0aec4904d11998216646884d2188aa0bf415683c485fb0bf416a83c497432e843724d0f872e3df21b5c36b159505560aa83b6823327b46af8657020627f200bc01723261744046811899a3) (ReplayFast.packedGroup 6 0x20444024def8e5a1f5a680c65710020d246e188c51bde31d46554ce985f61f5a432c6571ade31d446288651b8633a2432c6570a6635bc3fe862b19d21e3c5b084ab122629cc2e2875d1052384c4328127115933a63fe834910021f946558cb71e9e10440d6868f103a171464e84d719d229cc4858a71143e1d641158821024a21bc43d8e751a8133a63a8875d122643f2655cc8114e61d745604c818eb21d448eb449f900e0d8c6408ce91a823404655906106da207424f8e230ab22ca41ac8d7301de091c40888050e26392e2cd87b89c4733a46a08cab20c20db440e8423100a100c7118b511ae5388e6748c811a023504655906106da207424f8e1997be149e123877e893f34046748d41195641841b6881d19020d8c24f8807102233a46b98c771a020c4c4028e191a2e2dbc33a8b4b1b5646cc3f38eeb0b42381c2988a73131e29c46de8fff0a4e23e270ccce91ae632ac830880506c632046808d4106da20743808eb307ea3ec42c6835d191a1ee2703c7510eba265c48a8a7c9b5719ac7d34d7394b21d4452a4d0199d235044038d011915345e52487511489342651b8751146533a640389e119d227ec680c373188d33a64f0880719d220741b68c4699d332041b1880710222014674840316a22cac72d4ce98ab234241ad4ce7883e10840094c81990230ec6a08377196b4184655c817100d322e8e389f09903201c4f089c506ee311e40b9060987726fc3a889ba986f04ec3634c1d8ca2346a5f3cbe70376186a5f3c0bb037605c25e8cb810f263caa5e7cdab06b12f061b482ff1e2d2ede3c98b0c976b1bf417d8b898abe1f5a5c2c33d238a289c1b4836f22a2279c02089b09207168c2d08dc71d7d178e37f8c36802f176426180171206013a08fce23176e047a226c383129e388c2f18eb500a6113461d4b3d810e2be61c1824715f11dbe1c1858b010e1dbc57cc35915f22c960e0811a9633079c10b4ae9a33e2dda56fd11902d12b1650b876514352a960e88d60953f18d486f49ad8bb22c6402786ff098613f42c58c80880310044c9c20d010d25ce123803e924318b475b85a0922b3b8c88448ad9e9e073a450c65d1e9e1a2a3ddc65d1f2d1ece37b81451f3d1eae18280c9064d11e66ed86b30d6207d423c47798a8a1e0a3b7c247010d11ae2cf846a8c0f00943d54139902e04e20b9c593132505b60b3860681bf1eb43a2408581be02120b1c1630109059e0b38084822b045404240d781ae021206dc0db0109036606c808481db05b404240bf817e021205cc0b9010902de05b8084814b0294042401b803603b20b8c01b02e1006600c81728c3700640b8411b8032046a304c9e118b628f22e3c9c513c240c451e45918b222c922d5c4bf0bb617422cbce2f176516463bf85970206045c2c8842d180207ac7f68cd88b2316443bf858b0222020435385ab1362279c50c80cf0b46162c50c81030c2628722d5c1170b2e044448c80ef0efe07642c58595084620241ac85ed21ce1e1c81487b3043e16ac4f98b4513e916ae08185ab0602171c5238bc1101a44522e3c30115f625645338a4913b6244c5798e65019e2f1c5e790310c36002a2d5c9ad137a436c4df45918b8e1dfc2c58111010216444e18a4d13f2033c0818a6b101a3a3454a4591928e15ca139c20704e209cc387805089670e44730448b8ed61d8c5484365870e322a17ec08f0116128c259418b809a2a9206ec05f0ed61d8c3a780dd03160fac17781210fd225ca0c5c1050e1a16442c785ab010904163b1876d1c5e04141b280dd0ede46ac1c4841723be40240c582fd08a9115e6a787fc87d7020c4e0436b81823a321b2c80f0e9e1dac02f8c46855b33043bf4105820a1dac06e82ad13f62a0c509836513c10ab6407876b020a017c3a78c471c320bbc3f44105901e03743b6876308060fac08282ad217e4024660836a855b100c40780dd0ede38bc3b68763217e402417e915d03160f1a082c3eb0806203c06e805f0eda1dac3b1874f020a342c3bf844719820ab2082d0c70e1616746c6848f010a02fc1778be705620412228c94708a2111c5e843eb8ec60374041858b19550dae57484691b1907b65e18a3082df08340f640dd901e0372043c591010d037606e876d1ea63da43b5805f0ede38bc3b1874f0ef20e5419a87bb078e100c17780810efe3de41ab40dd9c5e1de43b5805f0ede38bc3b6874f1e4e0e5480b8f652036476c19a82ef01ba24543f48a9914522a0c4f089c5229e284c183836a820b353c8b8405f820a392c082805f0de60e540b741058ec6040c3b5881880bf16343b5819908ae017c54a8a27020a27e202fc1030ed6066402f8c030e9e1dac0cc83eb237e1fa21f5c10300be3922156cc0317ea44b202fc05f07d6240c15685930bd10ab63b5810300be240c3b781990de6122c3a786091a2e22842ec82ad1159240e1cf8f20915b2a64859914f10010ab61568a2b189a310c4fe42ad8fd218948778657055922861208bb487d70fac22b81030332443c1f5805f0ed6066437988a0891714643d7848b23e122860818c03173a44b21f5c45700be1dac3b7876d0e9e3c3445083eb115a2a521f5c76b03321d3c1f548ad8b261d0c4c948a193f62fd44f5445782061dac3b18c7080bf040c3b5876318e216340cc859300bd0ace89f8cc706690ab652886011001)) (q (ReplayFast.packedGroup 6 0x204440280750f720bcc3eb8575187101d60e0810300ea304c0aa81ae80ab1f940e0881d18260c1c20486cb1dbe01520aac7e5100a2e5c40e407582061d3c68e80710e5a1f940e0881d00ea1064009854b0b2635cc0ab8d090b020b6203ac103038201d46458155035f164c6b941558fca20741b4880512ae195c6068b31192e31d41a4834f1ade32ac41a855b14e632643ae889a80eb040c3a78d1d00e21cb43f281c1103a0f8c55883c500ea35cc0aa808f0a96055c6848ff90b0233a455b41578fca201432b8d010c5608920aad1e7002501d63968e0d01da2e7c2b640718fca070440e86cb12ae347437e86fb1a82127c338815500e2040c402815700ea1b644cb8a7307ba004c2cc854b035e32ac57b865719fa39a46b98c8b099210da1eec6d914e61d74489899700ea1f940e0881d1a3a1bec37e8d41093e34240388103100a055c0aa87dd0d96255c0cf8af70812304c38f8c8b09e60f746558e8f0cd22d7c63f8d730e63162c68b46d980ea1f940e0881d1a3a1bec37e8d41093e01c4081880502ae05544ab87510db2067c398865b19551cc63f28103100a33f4645871f1826102418383d91cdd1c7e0b58ab08db301d43f281c1103a347437d86fd1a82127c3388071020620140ab815512ae004c2cc854b035e32ac8588cfd1cb213246458c13086f0f8c1e38ab720ba03b203ac7e50382207468e86fb0dfa350424f8071020620140ab89570ffa200420880750eb21d443c78c7523ad01d63f281c1103a01c408188051a3a1bf46a0849f0df619c440084110ffa055c3658959132e01d4009854b177d01d603887e5020620140e0881d1a3a1bf468d8c1302aa1f740b58ab109e60f3c1e340719a3a1f9470986d90ce210dc009819f0fca1ee468e86fd1a821bec68487dd03822074365895706921ff468d8c130e3e32ac038807516be156c718878f187629cc63f8d17176213cc3f38ee48e3f18843f6817b0be91b663f288650f71055e76f840f060e1ffc609879102ad10de3f287b91a3a10dc3288e12886f1f9468e854b0382207463a8e13044b255c67f86d88443120475d41559a3a1f942018811100a20040aa875104d234743f28811100a055420188010ea21c7a0aacd1d0dfa35043f2849f0df605544088805080606bc3ff81c1103a1b2c4cb815715ed06be3f281c119fe20720abca731a123b7c112812b058e0bfc12e81ef0d5e322c02383e318760e4c5d8833b17d2345a0aac4031a3a1bf46a087e5093e19c40e0881d0d96304c183822112b2265c0ab8d4d044a0554800880482ab29cc3ae840312ae1f9408184270f72004c2a58ac107b205520abcc1308061f9440e819f086e040c3dc8157060e0edc1a587e7035e17d2110c7e5103a304c183840312ae2fbc4028103084e1ee4009854b0442055c1a583b7077a06bc3f387310bed08863a8898f121625443ac83071b2e35341128221190235d41ec83b697df0c1c20187f9086e067c7378b571dbe0f64640405596ae20044ab865d1956015472c8bef15ed19c63f286f90ce22012432c6f90ca22012338c7e50382207467f86711ae61f9468e86fd057e1bec6848d4112ae21946558c750ca2164c3dc4c1394462fbe3a88a1e95ef2564800486580e201d432d8af70ffa32bc3c7875d14e519c63f28d1d0dfa127c37d88651a1110d62018f8b0e2507063f28d1d038210d4338802d093e1be440288651ae5255e3ad875714e51be64088d1c8ce310d43f289570ce22014404833d0b9e3522338c67112ae1be408b83610482350437084a5086a070408b8361043e0d6c1b18d1d0e9e2fbc6868c3a97df011c12e8e7909bd1be65f789570ce2132425281c11a3a1f946dd801306c20d6415f80ef1cb604441b186f90dfa30ec8308d41008e40c426f812f1c2214b45af8c1297df255c33884c9094a070468e87e517de36ec009836106b20afc0778e5b02220d8c37c86fd187641846a080472062137c5ab8801025e14b40d28c1382fe32aa5f7c957022e32843bf4957a09619c236cc349195519c621a854d982a1dfa21acd1d0f4a1cb421a8d73022e1dfc6738ca0886b1f947418d1c8383347468481c103971e9436c41c19a1207043f28d1d097a1bec37287a3100a1e1c6528c0d1ae5070668e8d090df633bc0e0872d0ce2004a0e0ce9d187610d46458bef194a1f940e0849f1a82072c3a889571445072e6b987e50a9a072a5f7cd1d0df6304c215816c886b0df43f28d1d0df6304c5f78ca51ae60d6c2018435100a2d247254e9d97de339c1c3835a99df12946848ca51ae61f9433187b9020633bc4024bef9d3a129465280ef1ae634743f2881117de201274ecca51ae61f9468e86fb0dca3a0e3c387a3181a2012652cd1d16731bec56d42d988861f5a0e0c74f1a3a0e141208ff90df6329459c81c100261cb416c91cd200e13b43eb4e7f884231ba73ac05120f539a63a8875b12b2265c48983ad1445399630b865118ea0d243458f4f19553986538875114f935b630e82b6963b39248e241cb8fca34740e588651c25153632b8d6d020620120e5ca730eae1d644c7890b0fca31d402e8bcb116a072c2be854d16be198c58e41cb931e254453987e50d121a3c30b81cb0f72040c4028f191819396e26384c9022e15b408a4e4586123912711c20511812a86550877e8217131c264810a9c27) (q (ReplayFast.packedGroup 6 0x44fc685881301d2431c72380b900e6344c59991c504ea2e9c2728dfd152211445fa89d1136a37d48518a0288a32abc50242758e160e547b3821504ea236c2cc85410f050cbe197845088af02e422b445181d2391c05c87fd020b194453440e9820a0cbc07481058e160e5489f8451020a1b0435f8215092e123c80d85dd00dd11463858395227e2ccc2288ba7097a139430a88da88a31c2c1ca8f67042a2ccc13a88db0b3213ac8cf87af1af909d63858395227e125c247901b00de331c13a40e98e161b5c6c380e907122b6c58e8b6d0ce202443b691de81d3361c409870b002e39248e286710b3a38bc6c68ba7091e13940b18b3301d2114236bc70b020a19c2369c4970a011ac60b183c68ce31b0435f893f092e123c2b546699982021a327c0a1153519261ca84210c9e3f24324464f872a0d747a181e71675192608d90128c7f1d9442b46158eda38bc80d85dd998e45122eac38315f20b422dbc08705262b0c47a456b8e8e1d2c2b5851c88530f142158429002503de4c986c481e703dc0798aaa8b6b1684238839a8b330e247ee8649097a339c27a835906b625cc00944ad989a0d5a1c7c38f1f550f06047808b094625d21c7c49917a6021a130c38f04c10b6e3bf86e50dce13241e042679f8602e689e859914960fac05c89f7019e099c50782db07d60d9c17f80cf1791099e2cc8a4b07d602e44fb80cf0fca451c3c384ad2356475470e8266895b166452583eb017227dc06782db9a263a3453440b98f0e451c25685b518ae02e42cc8083072a44fc7f3824b01160b6c17180c71bd611522dac3eb0172283c2da8a5b01f216642db8d130e2629a22dbc7f91db647122daca750b32292c0419147135a28e42408a870d2a1f9440386b08173166405c844f8fca2a7205cd1470f0e12b477e8383227e2df42cc8083089e02e48a2843f1652045401f89990bd1113e8a387871afa020c22784bd0bd116662568599072a1f8c3fc858b215a1f942db917107c60cd411185b514d237f437645b7a28e162c2cc8083167916661f58a871336245c4ae89f7106a2d4c3dd457796da024482a451f894a33d2279c61312cd12b6409857709e628e4256851f0de629d4403858d0d2a2f1452545778a3e12b43798a75151613cc51b85770b1a45e22bbcacd0b1a292228fca91095a1bcc53488070dd913ce37f84ada28e3f0a254d1b91a31113e3c39147098e35f21d0c59307310e6e37986be87330e6c2ee89c10bb20e6451c8a930fda1fa415587bb0ca2257448b851e8737176451887e50baa25dc2b983890baa17746d443998baa164c67841f18f361d1a030c1f100c229a40818a9307360e640dc4061867a0e8451c8bc314fe09047cf806108062d2454943ff81aa00148b443dd99220ffc1ee4437a062247462d43dd9922085419c8c91042a18fc5a085b70d8d0cc632786150aee1a22197ce491a26471217cca6907d636844fb42d9895e2f645f589aa85a3254c75c80b920663dba115c61d1209089619891c483ff33fc41a41c18c561fb20d7c0d91b2a053204ac30722c901d636b82d10da501c61c08eb280b734743f28c471a3a20440e080710aba06bc61d807500b61f94684805512ae20146de88530cba32ac3158d071cb21fb46458c13030a2ec46358d1680e307040d78c3b00aa31dc03a805b0fca342462f895717261b543698d73095a01c4402809510a619743ff87510eba32ac73489971a0e39645f88b8b191621340ff8bb115e2345a038c10300e21cc20e0c6f900ea016c3f28d0900aa31dc4028bb700ea016c3f28d0918ea201404a805518ee317c5ba8e07035e30ec03a805b0fca34244008cff080606b440e8c9d070e36246b941af80aa31dc03a805b0fca342462f87dd16ea34743a781af0ea2070437c880504561ff463a88010f0e381c11284031cd23d3c3dd881d0d1e34ac2ba85651aba1f5c1e282f905e6113c4af8296845701d402d87e51a1206bc37c880510a61d440e0899700aa31dc62f87dd16ea34743a786510cba1ee470385650c56073472c87ed0d2206142ba822b0f0e1f5c17d8d41093e2eba115cc5f0da61ffc26b8b5d1715070603a805518ee1f945db84ad0af2201436981030aba34ac34441af8fca016c68480950df2201204aca730eb2263c03a805518ee2dd44ab8bb707862ff46078ccd11f2315416784a91d1e2fc472c809481b7036c0a641a1870a2e943bf405b8df21f94402807500aa31dc5ba895718be268402d8a73131e1d646668bfd11f2303c32e82cf1d1e39646628b8a80b71f9437c880500ea26842688b7512ae1d443ae899700b63d3c48a862b03021fb202dc8531342068432e89150da218ac458805a834331d472e868e815f193430b87ed055602ba0b9c677125502be2e0832f0d16372c3ed85f5034202bc5e583af20dd05563ac8ccd11f23a3c60740ab8c42341203ac0551cc101c668487e500aa31dc5ba87b91e5e187474687db0b42061405583190902034c539898f109e08aa02ac7e51a3a311c68e87e51c261f940aa87b900aa18942c68d1680ab1f940aa87b900ea01c43f68055079e055e20d816b078d01c603a808d00e21f940e0881d1a3a127c1b78c3b020e05ca0aac7e503822074328861718ea370c112407582aa004c2a58d1d0fca204440280750f72255c73241559a3a1cb43a780710fca) (ReplayFast.packedGroup 6 0x1abe2f18939006a00e412d81ef06fa0b7c4b286c3128a187479783cf15aa0cea2f1c0350072096c2ee8969006e0d4404f893503de24f41f18035006e0ce4745872e8bbb251436b8961007200d401b871f12621eec49a85e30bba24e41b686af1282096c0f785a10b460d34238848101820c1c4a8893d0d8e3cc441346af9cc6252403b8955098617744a287bb126a178c38f86af12a21bd45d0820d15b21b12357c9450dae258438f89310bba24e41b687bb126a178c01c8035006e096c0f785a10b460d3435780c1060e24f479887e912c9177601c871f126200d473189490f7624d42ee894500ee2554423894104b607bc2f185a30182212437d895c909301dc4aa884912a2040c4a6907712b23ecc5f989649093130c0bb86f50f6e411c8fb48479cc6252438f89310f7624d42ee89450bc601dc4aa8039006a096c0f7895d0b422b342388f3712a1177636b896108461772413c3390e9e31e44b247bb8e3e24c473189490dae258403b895506e604741a7471f928a01dc4aa8e6312921bfc4a0803500761dfc83a8de112a11bfe38186db89862a822f1c1030c26253200bc6ff1b0e178c00b46c38b2625322eec37706da1c7a03bc039007601dc5b8895080ef257403b8935007200d440e89310bba1b6c4a086c303de08543dd8827091e125c03782b306c6096a413c81112d200ec2bd8c0f12b11eee03b89350db625046af901a8d871b6c4a08077126a1b0c3dd45dd812e1a9c36b895d102a259440889690072236438385dd12822534328861717fa31d43f487ed1b220aac77947bb80ee24d436d89410d8a125c86e833312720d8c3dd46db902225a401c80350076137436d84710af6256240ec39116261c2410983f715d51b0e80d87770d851eee01c80371fc6317a397c0c1025a24b203bc07712d220444ae40779cc6252401c803b12ba20544b28077127a1b6c4ac877f0b260fcc328894c8e3f24b42ac89388db30d3c49a46d7902e2572355c6f509861bac36281e70efd1a7604b85c101fa2d2c4008349068639b2348c24118f519c650c8a291e5e28722d8c2930516059c0af851300dd0b2e3168d6081371dfc0f386c0812f0b2c04d80970d22261c6e989830c263a422a7c2fb073a36621ffc3e315ad0eee0b1806e871f0dfc424432992fa081404342cb8596025c04d86570d1d0b7e1fc90d685970b2c4d1832905bd0dee32891548653185c6e542cb901a269a154c6f5071e1f14629429f80b61fa2103c76303e1078e377904906b907762a7868a82d31b040aec207010d03560f3808680ef0f543f6862b1dce0f543f6853300ee009c3388301000609540ee40c39dce0f543f6853300ee009c37c86710602341c69d81dc80ef0c041ea8329004a321c3388ee70fda14cc0c380770d4e030c4148ef310ba214406a83750fb61cbc1da83bb035202a4154815c81ab19c41ea87ed1dce14cc1808329004a01dc353818701863bcc37c86ab152e05a450887db081203520b4c3010d5619c41ea87ed1dce14cc194802500ee1a9c0c380c31de61c7c365874f02d2321c1b181e31386033c1b88a4d13be26446298e7483c7048419e86f90d562a5c1ea87ed1dce14cc1808329004a061c33880c31042220c0f18c8681ab1cbc6e440c387aa1fb4312830107aa0ca4773829f077602a471481a90fda061c64380c306ea03544258859161e0572061c30107aa0ca4773829f077602a471487ed030e321c37c86ab152e293420480c301aa211c44181e39a460dea061c0770d560c0471486f9152e102450883d5190e0d8c1b885b113bd01de18083d506521fb40c38ee70a66009464386ab0ce21f6c03b83750186258453b8ecd12f101de18087db1dce016c39283d506521fb40c3853302d2009464386f90d5619c4189807714ee254453d8ef306e6450c14f8e29021221e41dd8a7101521a7c34e8825104e2174428887703c60aa679780d480ef0f543f681871dce14cc012867106023a6474a882910762174428887707fe0b2c30e807682d30c041ea8329004a321c3558671151e257477387ed06ea14cc0c3816900b629d41548725105220ec5e5885110ee0ffc06486d882d30f5464386ab151e0da450783010df20e9418990bf06c616c41ea86f90e620e9418990bf1dce1d3c0b482070b3516c604382070dae425a03bc4771dce0c0406487db02ba06a403b41e3881610340f1908c80ef37242d8807703c51cc65348f2f149507760ee87da8e3f2bec540470b8e120bec1c2827a8df3040c4088da28db33b343ed42a99d3229d20eec2a910d6077236bc27d03d631641da46ab902e1aaa03bc07702b91aae1ea8df3161e252a338cde31306385c2c6898a83bb1aac0ee42b794a22a6430e89a7124625a415b464f8bbe2b42324c1b700e518562388c228bcb28541b689e28bbb1bc42b245d58632168a2cecf9d0efd1666381896a89d710e401844e58dea159222bc69908a30c343ed432f8fda2a62168c4f520d509d60c081850261055600e856a81d31d5c0aa40b9872a02e437f80731026292c1779163152102e605c8395185a1f8c2f280e900e6270413a86491d26193c5a142759a9e35fc52d40e981720e543f185e5185a03a43c386e701420b42074c0e91c8e353c68991c50baa46da074c7fd1c8d02e619783951a1602e407484571c8d02e6385832f072a)))) (q (q (ReplayFast.packedGroup 6 0x130c100413d8efe079c0f481d90b7604843ee813d05aa0adc0e2877308aa20643e887cb1bbe1d1c10742b783b2186c1e582b685ab0bbc33b86791022200c5a3911e827b17243bf81d90b2a176c2dd81210fba074c09e861b1c020f2c15b86771022371438d42b78d0215a42b884cd0e9a083a14ec09307261dfc199820923b509a6776880884c71f5422a420f9ee201f440284ac8403025c01a8d1902ae0c1c5578d1b081201f478b855d000a21520abca21143e30f44e6407d812e00d41838aaf1a3610246c18edf1e2e157442a807d015a21dc3ed8ca3077a0a746f6413b8b26024a099c5db0ba204cc19a41058126164c40a810507f2024c2ed804107261f745d68333027a04cc09d808f097e16ac2748d470ac615c427c86bd02ad04ee0828393175a04cc1fc833303a60104049880d0bb601dc34080130ba2129426184bb088a114c13180d9041a07a47b982e90f0e12a2082c10500820e4c3f8820f0e9e024c40683f90fba2eb419980e105722d048ed8fb10a8a1504100813b09860adc377413b83de1f7463b813b094a1acc68c826922a9041602080930b1620341fc83930fba1fdc5d6833301c2190c036853f0a8614e410082d5012601043ee90e30276129425d80d9041a346408291548277176c27b813b0e350b561fc804107261aac2618fb111561bbc3a582b79dda162422a42018bb6023c25f84e909ee13e409a85ab0ae204ec0abc6ef0e35024e049880d00ee024c0ab812110220802135c0d906690806081826a83330b5433f418387c60cd20abc0e5072617845d68fbf20361254043902b0b720aec19b8bb10a72446430883cf02860c1c0ab41438fb61fb48f740938306163404b8035030601dc01d83930242134415b8143012606648778483192e0eac76f8d970402293c32b8c0d0c5618a43c78f1918923752100c097006a3b7c64b87db16962cd4351869b1056210c453820110450eae877832f8cae2d441a185c08613025c01a830b06121f6401e85530e79066619783ab060e42f40abc3cf07c61fb4514409389a2024c1e7901b07c614540ab832f0fda0eac1838a2882af18448df83070812346c1db864b02a6183a049c09314820cbc32b8b97237e0fcc2cd4093a17a024c3ee90ef1696325c59a84d10b4a11c429783b5060e46fc0ab844907fe13940cc86be88930afc20780130ffe14643c38ae50b350ffe04b803506160c244218aa91aca116423d91f8876b025c01a8b4b192e2cd476f87db1ba21b444158aa91132229c2438ddb0d26080607e82008757025c01a8edf1e2e370c36888990756297c5fa85a11db2374429884868757025c01a8edf1e2e370c36888990fb6240459a85a10cae1174295869d090d0cbe5208a4f192e195c1a8420f87f23ca446a4143902a01dc15b812109a2050c879840f0822296c8568a4b1696188c31387c2828720541c98143041d0ade09084d11c86025c5288923189a2a642d087ed06ae337c2ff82ab0a6220846b388b303b9060e03b81211a9e060c19783ab14de205415b43ab8242205401a8d4f05de20041a4841106a229b452f8a4f0bea2d2c6ad84b902f231221a8c035069231d469b432f80ee0e4c2f080e517623efc19b8bad079e406c24a85b90c22151c29c8d5f22320cbc68d8a2900b61faa0c1c077008213441a88d4f0726048463883f903063a2c5d680c101c20eac1ff861107690ffe3fb8b41100222ac2a843b58b463c2452143ab933a2de20c1c097006a353c8b7892313c629bc4ce8a5114c228ac1d5865903061cca1a8c3930fba03945d68818869f00747eb417b876a0ef40bd8e1480ef38b450980770c2e25ec2c68a0680ef38b450987ed079e0e4c7168fbf069d00ee01d836d072601dc7df8a0f102a0db41a7ca0312f642f20a1c0c1175901de01d836d079e0fe450980770b1a2c3c503407780760db41fc8a13079e25ec3f6403b808238e403b8143007601044eb89d1139604841a783510fd2277402d84e11e0227321a8c62513a10d3e04b803513a223ac6b689d480ef01dc1c9833501b20304020814300ee00ec4e88393066622ac33e834f157e277440a89e1093e2fd21a7c9d11ab627520a1c04100ee00ec4e883930fba0ccc19a820d042a030407080d923b60d3c8a8814306a2159435d89d51d1a168c4f0861110c50d4609f89e11d1a166c4ea4143891e1bd425e8bb909ee050c27d434f93960c1c1d2834f13b20d4457d89da86a31db42899118869f1bd425e8ba080ef00ec02083f913c20f3c69f403b80820e4c2f080e51f7e2eb41e7901b13c212548cb85b8806f075422a4035806e00ec339858b006900e602d86ec806b00d42248950806b251436b89610e5e24b42f189310bba25a403b8955007200d401b86750e3e250425a893906de0d441a7812d127a24d406083fe8893178c498807712aa1b6433a838508911cbe4a2807712aa178c49886750dfe250438f8951073a112436c471f806a00ec6f046d9806e17744b4803912720d4449e85e312621c7c58b86d8828b1bf4120802d028a31bc396471f8bc624c42ee89690dae258401c803706a20da449e8b1712691b0e686872d205d1abe6af8f7523b5178e33a86d712c201dc4aa85e306da0ddc1b98939125a386449a45e384aa25142f189390d5e24d4361892d1e9624f42ee800312d11b0e01a80371ce1) (q (ReplayFast.packedGroup 6 0x36a20c1c05f002e391c2cf81b71736060c1d08b831869060e38b8e46802f060c02f80170ae5060e2cf807305f1017e40b859f073e1f0c0c18ba900be099c68984e680bf017c03941839c8e19443e186250b6a3a342d080c108e2205c72387fd0f0e45548b880dd0d7e1b1c3a3870d127e0e540c145b58f861894376874f0b6905e6054817902b51f0e3e18ba9073e205c27947c38b26167c3e18d13238a0e7c72386251042346c5668a008f87391c504859f1a26471468d859310410e7e1cf88170b3e02e44fb80830c4a2f1c4e047178ca2164c5d4439f8b3e391c1cf8d13238a164c41088171a4d0e7e3a187171c8e2ea43288817073e30b484d439b9626314424b901a80bf344c02f87c322260e6a1d0c389101e0e84599477987b21172324cd130c921de2415c167078d20a65de8a4e904f13e40ab482596be0b545eb453b890a1ad2260c1030f5a1b9c37284c1097a14ec39fc2dd0e7d208e0f3824c9043205c1d1481f831e2f9a3d0c0c901a2183a3b8cfc9230519e616a86788e43195c3268e4702062ea21f8c22f09510fbe1c991a480671634390809d19220a2c1f883ef088200cc5d647218ed62acc3b88d4501ce02242208f3111563dca0dcc8150b1606e231fca3f150a18fc53041b98372296a2bfc1ad0bb9057640988150afe33e43908b1f093605746e7463d8eca00c2119c0e3046502d61fc80b50fed17661c2896a8aff1dac8bb86bf0936124c58f8a9f0ad633e41578c9082ab18f4648863505120552246c37318c508ce1ce823284a7094c47d87a10e8d0e2e176826310f909de260858109fd062e086818a81b701341c5857f00de269424682770472365406d427784ee0ad413c457f892a15fc28040178bb2005a3c1ce47102e2db43bcc0b9044904e61ca8d0b102e204c38682132186014466b827b12660bd46288ea502721de227ed1e30d7e140427e8bb90f0513f635f850109fa1db442244a3811e022c251481b85d221bc11844ef89de1b023f8c64d13711f5657e82e88f970f3416e8e32822b04547a141d7810a075c7e4473d89323aba285c73d0a151f0e02f8ade8f77039481580868efb1ebc3a64777811e022c26543a38746296a1cbc5b919221df4043414d81ca0e5c2f0804d1fe6053239ec87307550056043858b048e0052399c0e5072e084c19b472f8e5e021a35ec49b0d791cbe11d88cc8e3f1f14613416180d2058415a8aea8e371c241bf8fe68a7b14f486e42c588660b1238cc07b010d1b665cf872d1dfa004a36bc267151d1b463c391d5228d1aae35580128d7b1ddc36441f783ee0f6c48646bb98ca29c2355c42b1c651a7654489f506d2283233fc7e91cb219e63ac875702ad19d652e909d0c9a040c53546739aa6277c38c8a108ce308347454345868a170a337c3b705d107b60f68a6487ff0ffc42e4631903e291a307c3b502ad182e16a8156806b00d434e4097812e3bca303c035012e35b2079c035012e03ca074c09701d1178e04b8035120507fe01a809703fd11e604b803508f1177601a80971715174604b8035122903fe01a809701fd116601a84588197025c065422b806a025c115403d806a025c01e45c9806a025c3034101806a025c0804565806a025c75e4043812e010a0cac0970329157601a80972069154e04b866e8aa3025c6cd425f812e097a18bc035062d0eb604b80350759151604b8efe8a83025c01a88a4813300d404c453f806a305a295c097006a4002284c097006a420a27dc0351d9913e601a80971e3113de01a80971559139604b8ffe89c300d404b8ee4899b00d47ef44b9812e00d479e44b5806a025c6ab44ad812e3942254c09719c1121e01a80971c4d117604b80351af5114e01a80971135112601a8c48888b00d47104425806a025c42a43ff806a20921a0c03506810ede01a8822876b00d440d43ab806a025c55442e9806a025c42142d5812e00d436842b7806a025c415429d806a025c41c4269812e20a2131c0971075017604b805c841f025c41b4201812e20820abc0971795050e04b8035106904f640b8a0e82770f8c3b9405580aa1fa209acf9314f2293c8f786450d6904ce1ae8b2506b104163308c1a812b46245134093a2da2a1203bc71509ed00ee3a685690a7500663fe8c550c162abc50e400b8126162c03b803b00821344082813b00320f3c80d83e307ee0fd429080950d4e125c355803505de1fb4536891f149e28a45418d5b060e2bcc3ed85a102661a7c053800a812b0f3c2dd8121026a19c4183809509860c1c1e782ef0fda293c53c814308ae3b5403e835717561eb44d48ac2826b176c2c1813509861bec76b84f708e214246ef87870e5a043c2e8864b0ffa349209ac2ef0fda19c4541896314f104ce3f6834d13c208a4541409585de29fc3f6863080330a74035813b020a024c2c585bb00ee00ec020839302421dfc2ca8333066a08340f4813d0032074c099861b094a130c25f83cb00260804212880902ae1ed404a401983ce07a4036806b041e04d4213810f0ee600640e341358bb61f7413188110e3629fc09a88e104d2115209ac5db097e16ac09a8e0084c7130c37790290ba1083e0f381e903b201ac3ee82b70c360f2c10784c320ba2062107c7dd0bb616ec090820f040212942e881351c021c6c1318767224d0ade2ed85bb0242043c3b985d1094a) (ReplayFast.packedGroup 6 0xcdc86e83cf092a1fac3f6874f0c22162c18880850d8e1d3c02d85131ce629a2188ca5306fa2e1c50e8e5921ba1484090813303b21d3c483821f048e29943638a630eba2dc4349820f09622fe41db418b8242062a0dac37d19ce115406381b509a904b65d48a6b06fa05340238c5b1f26087c533812d01de0d7c67385170e95062e1be808703ce162c099414d83160d8c5d48a6b029a27541bb836d1372281c188838f148629a421388111e9229bc6a786b914a5109e1888a63031605345d48a6b13aa0ddc1b68a07071e290c3f282ef0b421fa4354847b0eb61d744838a1d1cb2055c22b8316871f298c4dc8907176203947df870121fe287480d81e70a42249c5ef8a6f1a9e31d474b8cb70692114a188cba914d605344ea83771372062c1b18311079e3ccc3dd8a428623062c5d48a6b029a27541b68a0706ee26e41b187e5066a01c4128c0c108d6290a0a6c18b0fca053452182ef04a2298c10987ed0fd20f3c3a790810c2a1b1a128c14d0fca0bbc3f48a690eb61d745d4814d148629ac5fb8a670fca0bbc0c589070fda16843548481146201044dc836f140e21e44088a6514de214c5e888a1104a0c442e8414d9752062c535814d140e0dbc4dc8a69176228745d48a6b1fd2294c5cb82f8829b29a4128818b0e36298c0a68a3106c63ed4533887914ca1a4c5fd833d04aa0c4c483812117623acc1bc8a1d079e221472c87eb0eba09a2128c36303161c6c531881114de094450e83e3082e452c55881b3018d05360c58ba914d605344dc836f140e0e3c5318a69102229bc1288a1d07c6105c1cbc3c7197e452a128c18b06c6241c7da8e591d2e299c65b887914ca08ce3498bd10ba1062e1b18ba914d627bc1b9836906ea27544dc8397140e27bc21385e10466062c1288a6881b71784119818b04a2013406d858f0b16464c2ec84ce84a3178438a82508317074c0c54427940e109c5188a07018628747a48a5314d220445378d4f16a2268464e83490afd0c76359831d0fd5109e53281250817030c50e439794861f9417782e6863f29a417cc81114dd0b9e3f6831f0b450aee0c285448553207c1e242618b3e33c46e38477120e168449085a3041e0c643ed8dd103231a7c1db414794c6040c53d40d38b4a463c0694141882a0a7444940d7873a035c0a340f7893247ec37a86c516ee237407b858d163224fc7d58141055209841cb85b91f9e151c32387ad03210986154826111ba12648fd86f50d8a03dc58c8fab0dd624fc2c5858d03de177c2f082bb05ce284452e89c3101a03e446942e78dea126436288dd01ee47ec58c86eb04c21784252858d05cd0aee2ef86730bc2129440c840b15ce0aec1e782f9152a27e457a8773144d0be62c680310b7e170c07c87f08577163415d82e7964200c215dcc3313f106463a786110576064472483cb0fd228a2130c8dd093247ec37a86c501ee2c647d58b770f8a1bd446e849923f61b1407b8b190dd6129464f893f0b1616340438b770e9e098467383610236022c173876b101a15ba173c58714be198c53642618282237424c91fb0dea1b1407b8b191f562ddc13085e1072e16e47e787ad1031050646e849923f61bd436280f716323eac64f8b770b5a0b9c0a082f901c646a471782c50b110be637a8b7711ba12648fd86c501ee2c647d585ad05ce327c0278ae90a010b9e24c87810f8e038c5cc41418b5a237424c86f516ee050417c877b009e3b120a0c5ad0182237437a84990d8a03dc49f858d03de2ddc3a784fd009e05046da82e7084e161e3f583cf078a24ea213c67314262cbc4fd42e78b5a237424c91fb0dea1b1407b8b191f56327c5bb85fd05ce161c280804f01c6480c71784270f81161e5dc87c70b0d03de24c80f68b9f1e6c3eb45b59142370c2ee45a78826177444a8b5910ce22b22b9c8a106a115263a787810fd21bb433680e303aa18447ae8a0689cf0bec29a808888df41fc33c43b18c2e1bb41d880ae888b1d3c71787eb01ce3ac2205c811141d0fae63a86890fd21fb4222852d09c90e862988096873f02441e4439986ee36da1c1c23510de083a17ccb4101c60e5a128c0db2402004a127c7d108a9079631481e4844b0fcc04340fb9d32055a00dc01b01f50736127825119c60b9465641b7805200942d341839e5234ba09cc5cf02e503762df8b351ad23ab200bc80f102e005a02fc80100be1ff2039c65110020d244d085f50352177202fc3490be617d40d485570bb9005e02f8017104201cc09c8183036e391c312915501ba27dc3f68de3079e47141e28cc107122db414580bd08d22b220dbc62513ee296c852829f0c4a1fb46f183cf238a0f14660838916da400c14883c7049a1d0c04841839c8e005c8a941398272391c02f8073036e105c11241398272017c2cf8e4700e606dc37982250712400c36f824716da344c5d480bd08de375c376413980be167c7238017036e0e2409c86490f062ea4077871314b504e602f859f1c8e005c0398821036e0e241ac82470fc617a472491c520420b446ca84c517c102e651c8a7f0eca296a039c01714b6017c7238f7908062f345a1401780be391c2cf8625002e0c4c1c1818300e62ea432880b9132a2cdc8e28139147229fc4d08801081610343458d9f05aa245c1f58a75039a055c3ae896c817301cc1c180b90732014c5be871d0a92))) (q (ReplayFast.packedGroup 6 0xeb450e85dd07c609440cf80c716fd050618f8a6914ca0b3453681410806105c50e815514c620740984141859a29b453289a1067a078c1be89070ab2062c50e8e59196e1114531881d025a2f744118a43011e0b5c7aa81b4814f029c1a040198032294c3928313120e050453182cd14da053414f8bed1f260a840f282ef0c560f3c0f783ef0a8a435c3418a07060e365c1a681db03e5050618f8141140e00641898d51059a29b412d8a690e3604b20a0c83d0032294c483814d03ca050458b8a1d060e365c72281f3860e0b020a0c14d03ca006452989071c8a050450e83071b2e0b020a0c019067a2ea453581411462002c34189b913aa053452986591642306c4788d4f083a3bbc13e873f03e6365c57d8e850faa12da0f9c4a514622ea4535890706160c243c38d1507e229920a0c9d50e4a00645298e4502821f64197830703e629bc50e820d042a10747778251052e0b641e08a64828300645298659029a079419e89071b2e0b0450e825113722c843418c1b159e12ac7428d51028109461f187e507262ec412883348583196472c816f0ab90a863ac832083e70cf45d48a6b060e28741f18e8b067226e4341838a82df1d641eb87ea80330b345368a6902de0b0c19e8313102229bc0f982a10de204dc3c387a50f4e1bac00c83e307363e1a150c31305860b3453681f314d2299440e8c7313a907ce67f81e50e4a241c531829f17da3e4c31582a702ae151427c8aae82df29a41668a6d08e629bc0b781e50e4a0a8425282c3120e303c53284c30f4e3f145188a630f720a7c1608bed1f2618ac1c882a713aa055c0f9847482df12940b784c314ca303c18f416f94d205bc53284a5181e0be20b7ca3105421dfc16389d5072205ba163c1d9175229ac15084a505861c94483836d02de0e4c4dc80471c6a137c238852914d2205453681c1058e298c3dc8f9303f211d40ab42c7841a3cda0b7c72502de0b34160416f841a05bc1998b8720210b065368fb514c50a8625285270992131c37184c30dc228c42bc8981054227541c8823b1fce298c34a82c11f6a29b2160c3f9175a0ccc04281ef15e2290a150ca31043e0b0c19e82550496014c5d48a6b05860db40cf85b113720e6402382a105d6137c1638ced058215d453487d915da1ce22d8c39303a6043c89f814f14c6175c5218bf7107915e604582da8543316c1cc80470542137c2bc80988a4f299410f84a523610b0e0f18a070a4e29940f1821f14d22ff417c42758586298a0f1ca0706fa249c537909919ce100c1ae87ff0f0e078c53388f914ca132483841e3940e249c537909908060df48018bdf143a29a4673905b03c6299440a8a6d02aa298c161825504e9078e26481e28b5b1dfc1498bb28ad33a7c811829102e511d648386951a3e11d45f283b48697299c27c87fc82bb03bc650402b82ba20340ae802b0b5a29941a58a630d2615a43ed8a1d060e108c503434b94da0574015841d143a108c503814d175229ac0ae802b080616b453286f9060e27bc89c834b041a27542c5897d0d0515a60ae841d0055119e5a88a5282bb29bc654802a82ab241c400865d0cb63964222402b80560554404879d14d105565d48a6b02aa298c2d68a65059a29b44838a6f1dc626840188ddd16a20fcc1d68a1c82ab11cc2d6801d02aa28746568cc12266063c30d8e2f099e432424d87c90af50556537846714da122c0ae8155041a25bc24d8dce82bb29bc2338a6d0b5a122c0aa8e4911ae0572233cba914d616b453280c313de083453487630d8e126c59389d51dc2437450344459d2e174201dc18f0c3500ae01585ad0076200c2b890c90d0100ee3ce8e3a8057007401d81e9195a16b4532802b0ad21d1471d880d0e9e287453687eb1dce0f3c4f78333088a0df45318963140d00ae71d8cad143a007401d81eb051e16b4532802b03860d845038307033e07a40b98a530b621d1423385ad14ca1b1c6728a628b63287418385ad14ca0764483874f101a29b40a687eb15e60f641eb87e90c5215722d6c4730b5a100c5d48a6b14de2d4401845ad94de16b450385b114da16e450e8ba914d62e5c01845b985263bd22d8c6cb0e4a162450e8cad0f3629a22d6cca101de2ea453580311bba17022c4c3070812053468d865d0a573b7c2954587837e34d22bfc21f11f915be7ce80868ad710a42a3c81f079913f61c382d0899f3e942b5446b85fe3b7a213d07d0d362f4463988f9199a06c42ee43bb85220a2c2d880130a223d5c1dd439b8832199a1c7ca53140e306c4dc438b818240c21c1c41703150cde075905486230e441cd42c3903a275213ac12d0efe0df475c8081014207bc0f48a6306ba0d6482d8f930b9a339c53381e3176629943a78aee84b71f9448382ef07d5062e59483ed17ce2ac2098c131187e04b4521813118c2168a098ccf1025b0df409689b90f760e3a096c37d1a8a27540c58a31026207bc12d901b0a7a01bc7bb8a6311560ae410480c1025a021212dcba914d605344ea818b1462011c09881ef04b6070469e833d1326148403682c303de241c531821903b209d43f58aef05460e0a13ac2a50715070613a81c08263011c5d48a6b029a0df44838333170e0cdc86e83cf143a030429087eb0fda40c4098874f01de1a1c3428b731b5e29bc23888010ffa38c41d686c714c5062e1be818b0666) (q (ReplayFast.packedGroup 6 0x300205dc42d01760d843e5842d01760d841ad82b105ba0b5a158c42d01760d6c16b816d02060a5c034828582e202fa05dc42d02060ac407782d92046192c2168103011e15ac14282eb23a602ec2ca85c114bd0bae081842d011e15ac16e8c8e85b305b421682d905d60be471982e107990be60818be700d2063c6498e9e85d71e1c2168361043e364c3db918a85b305b42168103007607ac16c836080770f1401d83cc85b3040c21682a1180205b416c811b870e046a16cc103003204444e2838313f636846dc42cd820610b4150838518010b1e182824a82db10b4081808d011605b40dd86ab078e0a84647416d885a0d840b69023158e06fc7d0416d885a0d8410f8a8b0f0e0b1c0b68ca1168a2a0a163c42d06b60d84045801d058e1b7c16686bf02520b5e22383c4859b040c2388493149e0bbc2d042c7811a022c40887be84471d1c1dd874483af0adc468413d8872297a08fca5f216616fa066c5a10b4603342b240838bc21cf200bc7dd058e005c09e822305ae0b3200bc1d7002e020c08f876e8107020c86242d7802e162c4104083802e402c0eb83950106088c8e284af101e391c5a88403081204f4642835a859b346c8e241d79026352c40b8223238a030c4fb4083802e020c2c58d8081070b3416b8817010616ec2c680190bbe0e244a38223238a193c4a7880f1c92391c0eb813303ce301421f8c8d06b50b5e40b8a38859b1c8411191c5027a203c68d8e46858f203c128411f889a047a0ebc95303ae3d0a0ffc1ff18190b1630b8266858707a48ff42c18b16292a133c58d0031088e00b82c1101e391c40b8267044636943fe4017994e005c6c742c19026352c00b8ca7010e162c410880f07e6391a158ce3317ce01a40c79204855b0fcc8aa42a183d633641e6908507ce186a13ac0f70029098623686e1017a0d8212dd1c5144d09467238a968497141c282860e81430d740508f4283e73e44107414d8462077c0048bd4825f3ee4675412d9d36332c2de407d87023a6c6658c82800b2d5c183807d000a1092069c559058a044433b85aa80f3083c2b2884f01a500ae18283b680330c7c1668a6d0056299c00c89ef029a04bc53280c3143a1fe453480790f220d2423587ff1a9e281c201812513aa43ec53186f10db2165408b8ca102d901e61668a6d029a04bc532801913de00ac683890714ce0794729805d116a098c43e820f10de29a410080c3143a0bb4096819f00f2197467f8f4f1002281c34781ad024a15f44ea90fb1b0a298c26b86f10b8a1b64529412d82aa196c1d5402b859a04b401541ed8cba1b743fe41e383f604aa015c1e3025e2994015801913de0b34536814d018628740e28a690f36341c537890711421fa43f68dc30e9e0aac1e787450e8e080414983ab077641542358a0683c704bc53282cd14da29a43cd85210c523d043f48a630e9e1bc43a28fd10dc9071620e8cd280570c7c1668a6d003227bc2058a690ff219ec16681e3033e192c536801913de241c0158a6702ab050c3fe402b82aa04bc53286f103c607140df80190ec644cc015879b1dae1d148898bb50fbe1b220aac1e3038a067c046864b17520b34536814d025e299400c89ef14d6241c53180c3143a07b487d81fb14ce11cc537867b1e8220040958e991a0e1ff4131878710fa2254176841304b2243410f83cf20b205520f6c9d5063e00644f782cd14da030c50e8a6303c607140cf808d0c9604bc53289070ff23d0433d8e991a0e1ff40ab8787069629a417d86fd0a6a3834804815483c7192c0f68a6f0d02152c0f18a63025e29941668a6d003227bc48388010ffa0b4c0618e991e82341c50e82630402233c1d58cff140e04944ea90fb0f2d078e0f686810ae2078c0978a65099204dc53441ed825e29940f186771b89078e239867a82ff05fc192418b84822d546738f9e82ab33041e383c502ce0a444c6412f907a00644f7840b029a00644f7890708e629bc68389a102aa298c7a08e990ba2080432e8cff1e9e22cc4008a07080606b4347857d193a294c7a589b9025e135c0238b7118da27520aac1551486162c0c541dd859e1772015c02b0ec615ec249849b099e058c15841bd97121d120c5ca6902aa290c239818b0d96294c6a781ec831729bc38384990af6162c5338d4f1999055600c89ef0c4a1fb41ed8260828303c427b4131881e2d92063c2ab111222c445f83df00b206140c081550ebd0066534813114ca031c503801914ce20445378cff134205040c58a1d07c606f43cf839b055906f64088a6f059a29b40638a0719fe04c453289a1031628740a0801914ce06f42c585ad14861d3c5fa41db87c60ce419a8391043106f61f1801914ce0e6c6608eef15620a441dd898d02be34ba0c5c13114ca0b345368ba914d6031c50389071cb23b84222827482ab16a424081dc828329bc1668a6d018e281c1898a531a9e2e5c12d8a1d17620e3a098ca691022006453386cb059a29b40638a07062629bc2c48a1d0262353c112825a8263006453380c7140e0b345368a6f0d96162450e8a6902621d3c3f4812d825a0bba098ced70f36003c3a3874505262ed412581bd0ddd04b60158086818f29a406382cd14da006453388790261031e1be833d059a29b4189890714ca05045298b6b14de353c2338de704b60fac1a48403025a29a4314881d14c6) (ReplayFast.packedGroup 6 0x8548bd8287223a170e69980848b73147413382a910220284163809505fe09f43a78863051a185c16c85c704a1167637885b88a3b028416382ff04fa02543a7851d10c605f40df82ff04fa0f8c0f585e90b3a170a2f4ccb9229a0a322e3c65107d514760f580a1058e05f40df809505fe09f41f1851d101a205412886d70b8e2d6c6f28f890b39171e293833304af095c7ce451d8a3a137c2e1cde50612306a050c17d037e170c15480a10b8d16be2d7871881430df43a780a11a8a179e04385f10a7902861468cb901021dfc18482d70142177e3788b9c814302043bf8de50e9e2c9c02781c301422f0c05e8285091e1c1c75745cd8b061b4a2e3c5c3051a171c30b85cb8c4a172a2e3c5c304fa0c0412d802103d60b342e38bc70b97099c65c42af882e151c294900923be01bc1e282af050e34cc00c45c784a20c14181828d0eb20b64328824b8b8e092c2f945c781560a322e1c17d037e1d3c2e1825b060209f41be83f90fee18441ee90bd1971170e406881504a21b5c62a83e90fee145447243cb8a0a01ba13fc3cb04fe0b0a2dccc73038516c65ab83aa8ac7022c161877288cb0eac439869515ba2f5422f8c0e886713e43ff42618c4e31020bec6a70552205465a4117827220442c6817d022d0926062841e82fb203421990370116023c3a788070f6a3a1c0178926822f20442c6880d100e05cc5708b73022e381209cc80d084605f409c8e891f8e411c009417d8b1a09844089099048e09243a78b6b100e021c23288030b6214745b980bd02fa246438881d90ac63a047cc4465a132091c40487b70dbe364c6fe8469007e2dca147c465138909863a7858d0f5a1d1c2dc8efd08661a9414782608b7b16fc52f45b98e9e1eb406f85b195c22dcc0b9899e8b571e1c0bb459b8dea130c604877e8b271a6c3c58b0c8b1b20444fb4589902a27ea1d8c3b10eae1bb21c5c31306ea0e2c06189c48b0f091c5e742e397be0b8c2ac40dd8c9a0372065c725019500061818000868b1f641a2457d8cae1ae207fc4af01fd135620b84d48af31bd4357422390c2088a212d051084915c603491e48ad717bc32345658bde190a2aac5ef0c3505c62f781708a3b17bc32040ed8bde147200cc0ed0031151e31980188a5318dc00c45278c76006228dc605003105960b2801882d705ac00c45198c1a006228ac6030031143e31a80188a0b18e400c44fd8a32006227bc50f003113be28d801889cf145400c44df8b26006212fcb6b054102ee3ec80ba81bb184c06e41359602097a065c6a70269000600080ca83371f940cd446b86d211aa26bc01d09dd11e6785847889ab0e1c69044cf8c3a1552263c7e5236512de1d1909a895745ac15444a38e2a139a23ac5ef105111ce1eb877888cf1bec36144658c120a32226c5c70519111e883828c885f1c2455c442d804a1e82079cb2301e510968ea87e0820f1c0c083441f80521592209c41f1ef504b61c0812c8817339c27e43ef8b161cba13bc6fb04ed0f7e38185d8879b0df426a43c18e1e44921ddc39118510ee63098acc875b1c5490043999c120b621cac81110fd0e3e8b38de4871724a412d438987720a121c1d143037d069e0d38cb886bb454412d434da20209421a5c4651965042608482dc805b1cb401643338b360062179c2f30fad0cbe509915b0fd10c960378cc7222225fc10c432186b20df41c28e48802f005c60f431f802e1a72185c0170ce50c2600b8674812b005c04a42f9802e1b3a177c017085d0bae00b8df085c3005c2f342dd802e277a16cc01712350b5e00b85ea859b005c54442c7802e2842154c017151d0a8600b8818851b005c54a4285802e28ea13ec01713f107ae00b89c28387005c54041bf802e29da0ddc0170e4506ae01485a111fd063e2f985f903563d8a0b6c61713f504a605786ec82071d6c37640bf896237dc03a879881771a5c34c855c807712bc1a24021885a040c010808b00760d848c882dd078a063c1e6403b8042023c21681030ad60a343bf80210206023c216856b05c2128c8114021820610b4010803b054230045a68103085a008401d82a1180205b4166827d03d206ec5f390f100d60634802911d0176408c1c38918817702ec3c387a9100e31dc39c89db14e63b444fa403b9c66070c1544021961610b41b0821f0176040c00c8021049a07ac01d83cd037e408c3c38c770daa00e45414021885a0d6c6508e330efe021c05f846900420a5c16b4021802e10b4650835b06c202ec081806d00d205c42c390230f461b7c094902105de17ac0278ec500aa0082094c06907023dbc66a40bb885a02ec1b082c719b23a7c5b482dd02520b0c3638469017d063e0c78284858f02ec216844706b50ac60818730817710b408180bb0a8e0f1205dc103085a02ec0e182e12046172c25141d988d21b1a0e1ce33052e01a45f340bb885a040c0b6828d017505b6842803a8177040c21682a118020d8c0ec80bb02da408c15881c3022e044400987a90706111c5b4815317ce05d42c5810319e200648868d7713ee1fb41ed8a7f15f60b1c2fc41c3817605b40e19022856340a40dd8b4c8387040c1588ad303850ac60778103087200620e1c0ef02061fb41e78e3d16d21ea40dd801282db040c21682a11802070c0b9811a817710b4081816d05b2408c05d803b051a07ac0b983610236))))) (q (q (q (ReplayFast.packedGroup 6 0xbec150434b86160abc1278049011a48420d3d211071e069c0f38369067e27ec1858049049e0abc312808d07120d2c5668382869701240f38369061616344fe833f13f60e3c0d3824f020e1bf41a541078afa27b2046c107011a0f72257c6fd07dd0e3e0f383690b1a27f4204858b13da2d24133433f902a4842024d21103ce0da42c689fd13e6012418f8dbf067e2d12024c30b03ce0da42c689fd09260abc09082550e4a14741c18709102a27ec4d08cff02620b5441680490a86069c46e857b071211c426e84af0b160e3a2a1c2b7118e0b543128bf50556031c3af8e5908923ee228ec72503ce0da42c689fd092623bc28e81a7102a27ec771862517ea214c4d08cff0eba0b540ab852987b2031a28ec1e706d216344fe82af024220544fd845104cd0cfe19f87fe89af1d1475384e700dd124e0f3836911de16344fe851d0a860e0c24989f30a9227da249d2110a860e0c0f3836906160abc12784930a3a14a43c38815176a27ec5f684d68a5301342f0852913ed15263c9881513f6151e3f587ed19fe1d7431585d08a870c2c0f383690a861c244fb454389260c2c12781688a5309dc083451d83ce0da42c689fd0926303401844938926484226cc5050139124e0f383690b123ccc0d3440f8ffa3064344424f849e079c1b4858d13fa0abc212881513f61d3c090845117ea099c0d3424f884a20442128815051a1d3c1278bf5034d0ae6207841108a5093e2c58de5069a0abc21281e704fa205414682d9049e075441f81ff063d093e2128363069a0c2415c8b83049d0ae62128815051a1d3c65d427b809a1c547d782b904f50abe0f38f13055e09f2212d21105510cbe0b282bf91ea0cca0cbc78103aa0f9c127401b8bb6013415f832f02a2004c00d819713110ff6061825a865f043c15fc5db1a05079e507849306160ff4507870905f6079c19782bf0f0e1f5c26c8a0b084a362a26cc1e7065e0c2c1fe8a0f0e120bec15f87870fae157c3c484d78e8a0c7a212c32f06160ff4507870905f60afc3c387d70ac2109215fce2d0616283c1b182bf18ce135a15fc7ff058e3c4c0e981e7071238b450989e506ea136400982bf0186341c2d3865d0ff913a600987090e5a059c1798c250b09136618583fd141e1c2426c8a0b173e30341c744d9865e079c1c482c71c5a284c50789e506ea31540618d070ffa06c42d382cf17fa0c7c3cf82e489af0bec22a87fd079e284c5b387ed0b16456a197ca0f07fa0b1c7168f130e9e284c2a4832e8997088c1e343fd858e48441fe8493902228521fec2c713ca0dd440a8a1307fa114632886170ae50ff64f28383102a284c74c88f304ce3a540d3897b0bc504fe1fe813e888712e426f401b89b2006a0f3c2c703ce4842172c4fd0e89079e1638f130616110c46e89e506c6079c3ba874f065d079e46e83c105ca1c542a7804d05f609ec0f387d7102a16042c18a1312f6041c03790cb03aa11541f38c4313fd110e18582c71e260b941b187150a9e013417d827b03ce27947d78fef11be110a172c54f0e2a0bec17282990f4a041a221ce2d0a9e013417d871504f6079c8ab8581020e432c50983c5018627fa1eec71505f6023c2c08def05310f2e5ad83491b563d846f487d486cf451c1b3437386260dcc08440838e1e03dc026808286cf2d6c133435b89ea470c1ad434b99121dfa18bc451062d02de0b880b685e305ac1e3426b8d4209aa161c40f05a90abe1b381ea84d71a8c216400d801a0aa2125cd5f1eea407a006c00d10220942006c2cd001a09ac12582878ca2137a135c30904971f6c39387fc81af075406b420b9e220a320f4c3091001059e37b87a7047e0bc437487d706961afa0afc8150519022e0af816701161b620afcdad0de2082c0f4856d00de057c1e441679742092c045c08b02ce0b0c1e4424b8e5a0bcc820416381ee3094378817d049640246d68163083610642748e25088632520b1c6f11b5a33dc0be8bff078e058c3d8424ba01236b437884170eee135c16183c902ce058c39684cb00de04dc2b08160844f08a466d417d89261afa050c6f71081025629383ca801b05f40df80a1001a089c12d809504960a3465c8625060209f41c391628497025412d830104fa32e47ac82df018208346ad8332844f089c16382ff04fa05f40df80a107260f8c58b874f0ce209ac76984910d7e0b7416682a9102216741284227814205f40df82cd0e9e092c5b5825105523d2c6f28417070e45cc0e1840b0de2072c1ad84d7044d092e125880d102a094436b8c548497003465c80a102420b64303828c801b02840be81bf059a0b643a7800d04ce0a1c5d8827d05fe0c0c18282c71e960c2415787f7051a1d6430b824a855f05f40df80a1050e2ec413e82ff058e3d2c18483e9201200841548251184a005c17c428784b6025418083870f7609f2006c0a102fa06fc3a782870a8e00345d8827d055e0bfc163400d84b60254006830104f90a1e0be81bf0e9e0a1c12d83010b5e09f2143c61101420b3416c8bb104fa0bfc1818305058e3d2c184828711ca0a343ac824a850f02845d8827d05fe0b1c7a583090c2230c2050c17d037e028416382ff04fa14744c9874f02fa06fc0508095058e0bfc13e851d0b720f741548287225615ac3a7817d037e028416382ff04fa14742dc85430e310a1e2a3852900de) (q (ReplayFast.packedGroup 6 0xdf400f83f914ea149c16d4133806602d416f8f59067a09541028133041206c2099c033016a0b7c102837d003e3d6453a818b05b502d64e08a75006627dc09991ab016a2a1c130815d14950986130831a816b0a2c05a8e56826729d40198385003e04cc0efcabb150d06c65438a75228e29fc854837b234245544d082cf036211940ef881a826700cc1c2801f13ee29d416d8033070a270453a8599026628e47878a4a894f091c1994209a08640ec45e824108062e8c8c1412d80660b7c7ac83f9199601c455988d5025a22ac25382090e9614e48ed44a79156036410c806d0e96159427742e385c6208c5ef42d199ce0b42096c3f90066332c46a8ab305be3d6409682050a0a036425385378f0e3152293c37d0a4e339c0da84f52059149e4558bb3069a19f20c5d0432076062c2108770877736ac2ee428b87d2105c6608332850f0dd44df4159936a0dd44f5413380660e140198241031604cc04340b5882e0fa43344033850e04840198a75141e2894204828b001628e440086510cae19740ac91bb14960014240836d13ba258c53f80b50c22149c28285a901820eea145ca0f0066289418390bf13ee41142a48a870ac2292c14586ff0a6d158601981588a9300cc53a90450ac2137a019c28714ea00cc54386950a92002c7458bb1147207bc5788a4a8a9329d40198548851729d451c831b0902463a019ca75050e0a2c0058393006628e45258bad0acf12045f4428b94ea0a2c2b0c7250ac2162c26e8a4a8ac327dc5078a5b18aa086c64b8b4b0d9611ac0eb42878ac2283c5128d1b050e41122b0c3e9141e27042b08a4b21d6157c26f45618b160e8c60d8a5a8abf184c784455d99fe00d2287c50f065d019e03385dc8aa7137c1d14549941e2a1c39b89f68a6f29d416dcce514fd0a9e15382da8a3b287c50c8bc5142d0cfe8d7910a85170a2c197c3e9065e2352145c5270a0a2acc037828b067d146e3008b2a846f19448b84159941e2894204823681e31cac08440b3860e056407880b28437283c10d89f68463296c3308231169216fc2e082d30ab606b40eb43ff81fa1c4a1acca0f112e2a4c5078a2508120d62076c53701d905e60bc8dc707fd068e32981a30d15064657981910fb5142e21686ad064d0af63d680df057a1d1c39f8bab1f56444c61b8e6a868b1a6c1a244e984c2092226ec61301eb194445084e101ea16842f983491cfa116c2854167840e059c488449b8f363f1207ac62301e9116628287f687e30834199431b8f7a1a5474a87db060a107c2d2831b21210d163ed834517ca39141f840278d2a1d5401341798b4605e42fa4123869236ac6ec85bf0fb6358c1d585dd061e0c34053855308b22094091868e83f3161c199402783f21aca012c029004a009c7bf88ee88bf0e6447743d394921a54522423196b6296a0eec1b103b902c625483ab016221cc1e941e183c208c2212c47b0cdd0ece3ed828315e1029e72085c11aaa115c053438f852620aa0ebc1d70f2d0e266cb855c87072b1451043698ed60c0e4308086855b1d94530402b860600aa14cc56701d907d60fa86b4800f001c22f84b4821f043c0b58c0a82bb099c043803113ee0a645a486610e26100c0ae82ac85330a64546436194f628545158f3b15190d6651289c1141e301c52d435182a62e321a6cd790ef90c7e326865114c10be650a8f1f14c10bc606f87ad16050ae62c5808706520abe11c8132853329ec72189091531094e12381328143313c050849b1922437a127c3b30be908de59582668237105c123835902360d820ffc6f509862e820f3c4e70e95071e1118ab082bf0f8c172800f07360bc4009410f82ca124c698801880930124087830902be2dac1a6830b084a0bec12782af038e023438a854f053208dc3fe8253002d071e0af8b6b069a01240e38787021e0da20e3c049021e057c5b5834d084a079c0e3831f04fa20541468de505b207fa0e3c15f16d601242128815051a043c184834d1bca09f416c824f055e04840f3830b038e1c241c18f4118ea3a6415c8b5082bf1094024815f00920abc0f38425021e20441a681211bca198430b8cff06a1043e212881100920c2c157824f084a0e241c783dd038620541a6827d03ce043c0e3870907060be426f449389de1d1217cc28d05b202ac3288f4113422e3c67f83490c15071e17d81bc821f2054146878718161e7c06181d3021e096c1cd8493038e05ac32882f88927192c17c43dd85f61bf46d385351ae2173a1c7c049084a057c024800d0dda172c3f443898616109417d824f055e023438a854f053208dc3bf401b8e2a0f0446e806f03aa006a1b4cc0d1bc90d2e16287e885cf1894173433f97660bd61458c9b0736146c8b0420385ea080c19942db8c4e188c1f08269111508fe14683fd04f9069e00788610e8a13f427784e70736004c804882a809348441a581e706d2069c4f3804909260f3c185824f055e0d8c17d82db073631a4396801309d208fc77488df11810b6e18580490dfa0bec0f3836905b6046424983cf049e0d8c3d287d70aea0cfc22a81c90d1d0cfe0f3836905b604642c68b8313f90b6e0f38369034e279c024830b05b6106c1cd84c924221bf439686e485cb1ebc17242db83ce0da4185858d067e012424983cf055e0e2463482a10e5a1bf416d438983ce0da4185858d067e) (ReplayFast.packedGroup 6 0x51c06181d91e96287a03ac01f009203440808373019200b609f8051048239fc016401f800a034400f890b14f2433c4f88a331bc6287c23b829f0fda1fa43928811079e0f6c3a7809714f611f47dc88a11b8603d42d4810f019e4154224846b1411007e408800501a204040ce801f090201d40ef419d81a2040403a800501a2040451e83b9033a06e4509827189be00d60028a9919fe247c859803514bd06e643c81250371040600289fb1e3627a2068c00501a204044f58a4f06e601140f1c0c3143104060688049020227c41b98375137606840ec881114f507660028a55099a29e2080c81101a20124138837307be0dd408080d104e204d40e4c6251db104d631283150b450406002833d15322a0c4e28693034242cc52f8b4b100235ac42983ba81a3034452284d1102229440028a4f13d6341c7a088ff1d32080443d820f10de20c40ab80c3143201144e891490256397c176804b04b2250c27d86b503c600246e882ff046a26842e8865d0a7d0346002827101a2242c53c90cf08ee1fb414f87e907b61c94490809681a309c426880d1003f204400f80759d3204d43ec81d8803f00145418ce5000a2a644d0830105fe007c13d8a2914261c942dd8f4b00ea2712068c81104e209fc0e480d081e71e6c0d340d184fe034458386fb0d9609c426886db000a2a648598a5f124a16f41a48e950fb615745a58dab08c203cc08040d184e2134406881c99d3204d674a81c90d2e0b2c28540d1800a2c1c4f0908f1d2a123419187db18561eac06886971ac613ec09a82a3085909fe138827b1dae007e00287d903b2007c545427b800a2cd417f87d903b22a648598a5f10022d2c0914271800a27ec5fa800513f618942c689fd1b861fb44f8875d0ea2016c45088ef0afa27b476b89f310a6174416a852884c30bec1ce827a846f00140e1869303b20a32104cc0f17fa23e416784a8840701141b941f58cd620040d68c9c83c701740ab889f076a12140fa41ab8c3a06ac30341e182ca03ee41f810e81930784064869303b103264878a35090211dc5668d550c5a03241d984fb01f507860028a3d0c8a077e54186930765076674a81c880eb00141ba8e950d26033c48f87db154a1694182847b00560d04461886d11460e345b8807503c23b4461082ab0ec1072674c84770fb60c1420f82830d6906e600291ef21c106760028a79147a191474a800513c2423c47688b715e22b3465e8ea10a660aac216418b88d6078c4e541798f3605e428f8d2c82f31bec2538e7a82bb117c3034151800a291452483d3149e1d4476889d11dce011450c413f85f61bf45dd409d813a29ea096c65b0f1e1ff208acc770d7502a632887fd0f1e0d2459586131ab616d42fa85f31142391405485070cdd02de5068d1b1445001640a800481430a1c4fa409d9412307450f40958a0617ca002c2a9101a001203ec39303aa03840a840599ede0452019cafb151900160028a92803f149418d4005803e028400283f9080200cc7ac807d01821dec22c8d5b149500ce00f80a1000a00cc02c80950aa645c204ac3931da61dec26c405987260fe411b86711d163b4c13f8bad0ac601ac05b40338142001400583f9003e1c9467c84010c2200cc04a892f1b6100ce07a8a4a800b007c019800500b2077c0dc4059825a46ac3b58059012a1fd410140598ed604b467c8b1f07f610fc27391a6800b04fc01980a10242007c02489f71496283c67f846b000a0274308815d09a2154c6e186890d16209402c844882bb007c050813f1496283c4fb804919fe00cc2358121000a027430880951b860b5414d8a390aa627dc50782ff122e367c345815701a20604255409d941e33fc090809d02ba2d046e181750892154c345415d93ee283c17f891700921f941d283e9013a2d040ea8165033a030425582a7064d00165129045141e10242dd8d1b0cba00148dd412d8ed60cbc04a8505025904fe1338033803e00cc52586510c2604fc543817902ba46ac1f48f0882f3184c32889f7122e283c68d82ff114239146cb8178827f00cc52586130e4a03d2019c0a1003e27dc3288033027e062c030413f941e0bfc507801f00662a1c32889170ffa20043c8878f0822365c174858b14b60ffc72283b68143007c09f80a105be0834199801f027e02847ac80c11ab6100452540a1827e007c0e480a1037306e48d540a183b2072409f801f0142077e36885530ff9076613381c9938227dc1ba813f067a007c3288da116561ff41a48a4b00662a1c1bd86d10f1e03dc4ee8e4914723eb42ee41b991ca05945a0851501390286145838503721c3c8bb8211012a02820dcc76b00a206e467c80950a0a2d8c10881d9093906e658f83fb0896079c27389a9223209c20d8cce706b5062e07b837a82bb1b443fe413f938204fc52590eb02ba27dc26f83f90abe08da0aeca4b1b42137a09fc2671382283c099cf1f006100ce01984012356143c29b8368825b0bd427e8570816b1cfc73586ee814304fc67c40338ed60d1c05081b8803f00cc53a80b5070e007c099812d03bd04ce01980b5067a04cc8d58e4907d23d2c26a83a314b607241a4880116c20eea099c033016a0e1c00f8a7503420e8c52d82db070e29d448b81250b32289451c80611496029e4008b4b014e121a05aca75006602d41be801f03be00cc05a82df0266))) (q (ReplayFast.packedGroup 6 0x37e0028a3c817f001453c40af800a28a201fc005047d00ae002802b14f202bc5b589f10186287c00f803f0c2e016c3f6841d079e19a2057c005005629e453d800113e2007c0b690b114aa30341e180c3044a287a015c001005602bc4088a7e815f001405f8a91000202fc58d802b16d600e45b586930c2e3d0437691370fda02bc1e78a5b043615a43c38e050afe3eda05fc81100570014000801f01be047c3498b1b074e051c0a68d071e82162c530802b100a1f32015c263119e083c34987250fb62c1405f802a829b007c0008b1b0d260e9c06188531a0e08cc32e8cff029905b62c5801e82b7185c039414d90020b142da405d80ba3d3c0fa88e2828f27f408f80011636037c00f858b02571a4c1d3811913da31d46d58232823f037c0008a85003e00044f9858b215e295c63a8f411d32044e1a480fb9b56434206fc0050002007c4fd8a830b16037a079c00515062f44174886f056e22bc54590f9199e05345fe40df800a2a6442986930fb63a5418280051532247c52f811f1b5612a2052c0a500cb0f6403240a59d2e1a4c5e88ee30ba21174764406780ce2d22007c30f1b5612a415b83ab19ea22bc2318340800300140078001014a1eb45b58a790c2e16343f687e9079e0f543a78a1f083a132a052c00500022dac007803914f1009620e8668801f03ec05280010b1a2dac0618e99015620440128a250c2e1bb414f874f0eb6003c06f8157038a049428188590c9605cc50785f7031e296c0d180f281f70294000858d16d6030c74c80ab004a20444ee8a2521f63c5430b86ed150e055c3f6874f0f5a21641e780df001e218411181c50a062da432581730f0a17dc52d819f01e737e40ad40a5800a46f4000404b943604945024027800a297c50989c5088e044c64c40078e9e03cc02d4001803e099c0028001000e29d437e8a7b14f20bec0214007800a00040038a9915260e5402d80050dda2a62003c007004e3a6405580c30002012c48b8a25024a185c3288f41141e0d241008bc11b860eaa025c2fb0dfa010e62a8b2b0ff61bb430b874f081d00263308b5b169636ac1a481d6800f0014548800120a6284c013846b17820bfc02186fd123e1b2c3288b2b18aa346c201914f0f0e001c52f8e0d18ba02940048a3d1b2203ec02586190d1606040bf40fb800a2a4437e878718ba1b2c0fe87bd1d462a2c0eb83cf1d82152c046c82b0025012e23c8269075621742ab815b0bf5002600280091521001e59586510cc6012c5a580070795012e55d813e80870004013800515221d3c8298a130ca20bfc17d86fd123e31543c387d71782346c2ba8009147a364434480430c3207f44138550801300148298a13003e02344e28f1f1bf50006013800114f6002401fc0050dda29e2004c00514f2016c3a78a750f361d1428180ab0e4a242c36586170ca231545c78b2b0bee0d2404b81a90662075a000c005004e000454c86ed000a2a644f190fb151a2a4c3cd874f0e8a140c78a8e99124602ac100882f04c621f40ab81fb1cbe002451f804b1dae250c53084fb015d002678a8e99015609a442e820f018607ec65e802b091a0c8c3f38e1e8003000437680050002009c54889e1211e42dc35b87d923de123475180fb000a278401f800881f70014297852308fe17cc51e86611dae297a01fc00513c2007c14d83d112e20874514821f0326021a004c005030a247c131888d1a460f82000c0270d96007c2cf8009004a00fc3ae875b0156062c100800113962f041d586171b8500063ae80ab0eb6098c43e820f113a21c4100875103f600044868bc10fce0eac33284e0807f001401286cb211e284c17f8bc11c92010c32887530a661382004c33d004e1b2c012803f01561d443ae875b0186098c44a88cf0ca22cac0f68b4e800307ec09582ed04b208d400480010d3234f429d403f867a00fc724865100bd00fe002908f13c200943a7853301f6392451480430ca23154595830506921e1c0a38a8b0aa22184111800f054a1d148ef82590a22144c10f8013007e34a20a3c651025a1ca425a40fb830e06241954027804e099c00f402793ee00144fd802701f61fa2013c005028e0bec37e802713ca27f44f888ef13f61d3c02d875b0b9e15d40b686510fda346c346818109c9051e00f814704cd05462048f170a55051e00289fb028e05b43f44147800a27c44fe88ef13f61d6c07d87ed1c9213943288c7481f700140b6402793ee414c00289f713e223bc4fd89c91c923e147a08417028e1fa43f586ed0c560f3c2a283c7004e059407d89f4828f00144fd874f00b61e6c0d3822302da30fc82a413f96922d6c6d58dff05a6075a080c191041d007e080801f149504060028101003e27dc12f8917021f356c06786068203001400f8a9081a3001415040c9800a2a4203ac1a10191007e00f8cb900ea0bbc002820a80eb007c03a8cb881933d2c001825a80eb09f403a8237037d01d6408807504f902361ef8261011901d60df8075058e001417f81c9051901d60028251051a189414f8ed702f2379200fc005003e27ac52780c31432080c00f89eb148a034451681510e4a20445288005149e27ac74c8d0711fe3d0410088cb10f6083c0618a19008a27448a48e5f025632f40238453005607b445083230fce30ba00fc005003e012403a890b14f227c41ba89bb0c0e) (q (ReplayFast.packedGroup 6 0x63c47f8c0d0cae2d443c38143026e06b466e408b806600ec724801b0d96440c11b808d09bd00ce01d803f00361bc461280f7009600cc80482670dda1d3c0b1817d1b5a2e7c1cd8d8b0115023630b865108a21ff41a488a11b86008c0eb815507d500ce01f801b0076012c72491031f0a23dc01986f104e9012e103893f1b6500ee00d808d007629440ef89fd072a310c3f687e908ee0f6c2ea8a8d14561d5c0928a150096137c6d0815c8097248c53085ff1c8a0e2201dc03f05f61bc4021809500760e94092804508be15f426f8a590096088c4f6403b8132279c72c87b30075026658487b3006502563cd8763034e059c6d9408d807e006c37880f707dd00ee22f803313ce27944fa8cb7155e05bc0f288268067030c4ff82231445006e01f803b003639240198251197205e40f4825b0ec605e4312808d0ca21ff43c3809480e70cf40398184806700ec01f86a7006600ec00d8e490132027c0dc8e3f028e38e44d082690e4a0a2c26e817f03c20bfc89c84030505027e01d801b1c92026401f86a70c4a2fd459f857d013e078c72783ea83c718943f682ab0afa2cfc3538d0703c609ec52b825f1e9601fc4de427b8d4e09ec68386250fda0aac6e18b3f067a1684353853103ba025a12ec4271355027e31287ed17ea0aac59f8e49139a383c4f384271a0e085a04cc9eb1c6e23fc5238a1913a2341c21389a114920a0450191d102622f040fb809f05aa055c04c885f0c5209743f48fb9024e073a140c33d00be06120f4c00d17e9023626f830903d21ff42018787011909fe312840e83db1d8c17d81790c4a1c241408309081d006e01d803f0d4e006c019ca8514a2047c49181df13fa11dc0f687ed0556175401981e38e4a085a0cac1e31c6d061620b8286803700ec13f801b008a00fc353828d030a08b42be827b13d9061659a872509ba0a3c0a38e2b037e06140bf8b5106920d0c0ca428f83c218943f683cf057d0a3601d801b008a09fc1d2833d051608b4312857d1b86295c0ee8a588517105c39284dd050f0784141d133066509fe00d803b04fe0112046c1e122661d1c3a284d709260a4427e83e701190a063b185ad046909fe01f870904fe051c1408181199e137a140c725042109fe17d804309bd09ee5fa86250fda0aac6e188a1167e11dc2ea825f15f62cfc3128097141a14c47dc81310b52033c2244261882e3d2c1cb401b8076006c11b826104c727ac0838e3e84c30c0406181471c5606fc3c685be846f2864057857d1435006e01d801b046e23bc4f58e3f13e6279c4fa862517ea0fac0b787570cb6396422e88f8846f095411b80c3028e06040d4869b196e23a455780f2846f062c05788f71442288c450822302aa196c0ee401b807e00ec3538725003623bc4f58e3f13ce18945fa8e590fda0f5c10bcf8f012d006e392801b018638dc108c4dd09bd006e01f87630e4a1c2450c818b0af61b0464484dd08e208442d48fd7019e444c27e84e713620e7400d403b807600fc11b8e4904b609440bc858b0612085c006834a842f1d8c3fe8217100108de0e182510b16379412c91730599088e6838236807700fc2c5803b150a047c4918a6104462a3434d81e5044f04a413342238ec6395451f80fb8eca099a01dc58b0076392401f81f501f6088c11640fb807639242c58227007e07d411180fb13da3e6c60640fb84c2341c8578a3514ae29f41a488c51ca603ea130c261084e4352130c9db22e6274a111c22304cd089e01f803b1c92162c0fa84990e0e15ec130822713ca117c4f989ed13923e6c01e4227807e1264383857b007639242c581f504c20e641338c5508a23b1c12f826305fe089c6e642618e0e0cf402f826083eb46bc47b8a21143627343fe880106922e0412187631caa285c0fa80ff0bb909e630b846f0dd909a60c08c7303b9098e50684271395097e6838a7d141608de72981e5046e055a02fc6510c2e017a111c6510ec62cac3fe821787e6100c3c38ea70446085c69c83e7078d08b60a381bf199a060201dc03f0e120bec01d89fd0b1627b460687871f361d8c72a81bc840708b414040d582de0794100403b85f600fc384803b023e051c2c581bf199a1ff40c087870ec615ec3eb8e5508e215d406f820309b500ee17d803f0e12035412f858b0076096638482588077098c5428a8d147e298450a869b0075098e021826684bf237401f40d5807e097c46e80d484c32ddc6af878102ca477a06ac169070a0bec384805104f203543854169882e0e14384819702d1097e19e87090186288451589a103ba288c12cc76302d1077647c8ccd03ba2ff201fc02b0552204401f42418c2e2e3201fc02b02da0c24128803f003d001e1a581790e9e0034003879b0c2e025604a8744847f094468d8e4920a60b1a01fc179007e0d2c112800c846f33fc0a187fd0ffe196c16142359616104c8e14005800a0a3a10ec005071500860028020827b001409e421b800a11d2105c00523b1080e0028e028197001406541fd800a127a0fdc005089907b6002835683bf001462641d9800a3fda0e4c0051bf907160028482837f001485941b9800a300a0d4c00521f1067e00290a6833b001488b418f800a43ba0c5c005237d061e002914e830b00144924181800a2a2a0bfc005142505e6002828c829b00144e24147800a2a0a08fc0051531) (ReplayFast.packedGroup 6 0x270408781331495004600680070b1a108c00c8b6b0006185c00f87ed079e2dac30b801114b60d445b4401f96d6185c3f487ed0e9e0f3c00f8021198215a401788fd1c09007e5b586170fda0f542c580948037043c5254019800e1634006800300320dd44e04019800e16345b5800d0c2e006406186ed0fda1d3c1e7801b161602445b4401b805602541a3804a803300ac1c28591000d0036006801780060322006c00d002e001c2c6800716d6185c3fc830b00561a9c0018a7f122e283c4ee801105fe07dc1d287e919f600641d1809f0d1214b404b4019922e2dac09085bb0c0e00c45254017801a001c00b8423070e00847a58c0105fa34341268e051959005e003858d08462dac1c380170186344450d40178846386a006c0030192001c5b58017001a01240158121000629fc0ae804511ba18f451c4017800e2dac0018617226d00361ce800716d6163421185ed001a005c0108e4d204234346ca8e050026145c3a2874f010e007c0228e670915005e00b8147015e38ac180864d0fb62f0c34980df017e03740418e36802f000c008c0c314490036211859500ad001e06880039022004400d800d0092414c084827d06e207ac1b180070de2000c12d840b2042161c3d28d95098a04da001c01100360034024905304fa000c1284007802209440068179003e0bac11f800704b50046006801b0092414c1b9858d00360034024905306e603c41b18e4913ce102c80190210f4a091c6ca84c5026e021c00f400d9022006c024801902f209f4128801103d60dc416e8027001a01fc65c400d838609440bc80c304b60964166800d002e1fac8f583cf1c15009e13e801b0386012400f81790186009a008c01100320c246f281c300662f0c14240338066004400c83090386094413e8179003601241b1803f1c92096c20b81971caa32e402180170ff9010e3128072807f09440bc80830a9e32e410f8bfd059a07b41fe4033802200646f281c3003e00cc07d82848067007c1288179003601240218e49004f0cf40ad82668033004400c89f313da04640138bc313d1009e4fe802713e2006c02483630e0e098c46e84991b1a3e145e99002804f38fc477812a8033004400d837501d200644db89c7137a195c0138bc31365009e00d802722e60282013c65700360dd40a683730e120bec3b18e5504fe056200cc0e900360dcc0088049028a0064019803f06e6009c02282e7021500ce008801b00920dcc074814500320b841b1804d0286006c1b1804906e603a400c8011028a0b840268033021501363b1870905f6105c0de8c0b021a074c637814f04ca1b02019c0e9003601240088373028a052200cc01b009200441b980e9028a00cc00c803f823e2a1452880d71519006600d8049002203a4019822d00360dcc02483ad0a9e08e407483c1002200cc14b804d028a1c2401f8417008a05541e28e33201205ac21d8018807f00fc0618a20807f006c01f80c31446035e09a8afa80670dcc2a7870905f6367402683c106ea05143b18033023e29440b08923023e08e44d4860701ad00ce3b183730e120bec6ce804d0a9e0f040a28163028e38dc0b383a50066184c03941679c6e1c9411c89a909ba035a0b1c373028a0dcc3848149008a05860198155966a043a019c0330af5035e0f3911900de13bc6ca80d68293030c11b414582d2237412c80270287047c0618a2a804f009c08540e980360dcc1ba80110092007c0748043136e271c0a689bd1376195c349831d043a089402d40e98c7e03a4085c1bf033d041e5e180de81d3030c06dc33d00be099a03aca1b235e2f0c50b40438e2a036a008c01102da010c00d8363009209f40f5837105ba0bec083877e8087004413e801b009201d41284011803605b407480f10e120bec26f801113fa010c71f4011803603a400880f0820f08e413940ff897612fc673805681d3006c0248f4b01d206847c240e9803601240d08372802301241b18375138e26f410e8011082e08d48018057043e2ff44df8c0b0a2e34bc1f3826081c7396465b82328037204400d40cf94fa244c52c8a0d146e03fc4ed409f8d36185c0f28b8f08be02ac0948201140a274c44782ff045e068c20a8aca8133011c13c40958316450450c408b8c9a0ec2025c0c3070500fe0ca89ea80770b245ad8aaf143500462158010806f1fa43f683d911d203a2019c497091e40248ef90cd02ca466400c402d93a2109c52440278186288450b8a1b04862e54511401b803600fc0198b91023e38fc01d8651004e38dc6ad8613019e03d40a680a9074a000c4008145030d009e019811f0076194401f801b0de22cac3fe8787004e00b47158cc30cc500b607b80531c72037c61286f1173e3f1409b8d8b094a05840378b190d8a11c471a814d0bae0754071810b0291009e20180f7184a1bc417d842f005a061c804804b004e0e7401b404b984a10bc3788e0d18ba1ac201dc033007e006c08f86f109be2bfc715403380361b2c019803b011a2944491810f13f900ee01f801b0076022c025803309be025452881df13fa2a342d187ed0fd21d5c18c82ab04d61f6a04ac095020e27aa04ac11b007e025422f80991142027a08dca490afa296204fc22316ce055204cd15b044645e204ac6f1082e02543f683cf20aa0f140b58f450e5a046c0098137098a006204ac62522f2)))) (q (q (ReplayFast.packedGroup 6 0xaac2c58a5b087219345c680ad204a1a241d7852d020102ae0008b7301de00645b586ed0872045c52d40a1814201fc064409996e60264077813c8143048403f800f16d60284052c9170149028600083930f760282019c001161e10e41e780331481028609080ab001e01fc5b580a11fd202e2061c92701622dca050c00116d6002c68680a10dda1d3c02d82fd1c0a0d946e08ae081630004072835521fd02ae58d807f001e2dac052c6071495028e19480008143034c000405d80ba01e204cc00107021642025c61d1c8a08ac3ac804a8117164c83e809881072cd4303407f9022003a034c019143e00f61d38544806f00043b187450666083403d86c10e0e444a007c037019200dc0a3803d001e010e71b811f199e1372007c001006e003c40e8e39023e02bc0a380431dc205fa021c037023e00f4328800f0b1601740cf403d81a2003c01b80af04ce00040a3881d1c72047c770817f09be01e471581bf020d00de01b8a93000200dc5158a85001e1a9c40e89e3007a01a40218a1480d300dc034803d800200dc007881d13c601fc5158a8501062854183858b14c2248c01e87db0d9a198a041c037150a003c03f858b14c2017418f8bc3147d01fe0688001006e28ac542800f0d4e20744f1807f142a020c021ca5104520c1c49181df22721fb43f483d907ae085c06a91b100862d12041c001103a2a144f18a1504520c1c4919139080a101c4c28fe914c203f42a08be280ff00dc1338069800229440ef8704809b0204199403781a2003c026808b006e2cac62a84090ff601fc0348001103a01e48c68b3f004d01fe479802680d300041be8d450f02179a02ec00106fa351490140378002022c01b800f103a01348e0878700e61e2402e80cf0ec61d143a384e70666099c03d828900fd0176000808b006e01cc007881d009a1c1c005910d00ba1d8c1f886c0806f00041be800f103a022c026826700f2014c17080370ec6026c040808300d20fdc7eb8f7709de331a041c001010614f204dc00100fa028201bc09b166a00da050c0010a7a1e0427387451a1a302a01bc57d0c4a046c01b8a56813f00041be913f00fa1e0429e86bf092206ba03cc707012e0b5c02785cd0002025c027870706fa406c29e82b3091e14044d280790d7d026e5208cf31819025e000837d0e0e092a04ac3d702ae025c049c4730865022e26f84510046009a041c06d1c5e139c7eb407fa2260d3c24e405d91d2396465b89a10756216c43480d52396017203cc7d30369009e00c802680bb43044e58e15060e102405183bd1c52080a026c00f009a08dc0008a25103a07d2026c8f70b16286426f803f8c3a3cbc73382ab1f1e0182019c36b1eed003e01f80bf028e1a4c0198e2b023e02bc5c8804d1c6e1f6c22b86931ffa0c3c6d58aa511d20824212800e809b00cc01f80bf028e047c3498bd1002338ac057811f0022051c47480bf0d262e440df917304ce33d43ed8457096202c2025c3d70fdd00fe019804d007e29ec7c18a1e807f013401f805d0066012c03c8a568097012c02ec04d04ce006462a8b2b0ff645b4588805c80e742bc049404d8066013453d8a5500e615f45224073806601341338a7b00322954330890b00bb185c1f5404d8066013402e8073150901e62be8a4680e7295c74b90af1cb23d04089405d80320134019869316360e9c02e8a6100e6294422b87db087a24dc1878157083e2c1403c88a9062e304402b850c80e700cc02e8a6116361a4c031cf41044d017658d801b009b0cf40198a21143628ac3498ee3074e214c7fe8a1b11ee46bc5a88c7500ba1772019c033009a051c05780bf12c605fa030c0191e5e0aec7464033803201342c5803314e229ec50f890b141242e452290cf11d233fc4d083071b061e243f681410a8500ce0268033007f2a1401f8a2a806701342c580611442282c5238e970c4a396467f8f411b860c1c01940618b16012e3498b11074e038c02540578c3a3a3422b80c5019901362c5804d023e02fc2218e36809b162c58d804d150a29445158a7b03be1a4c1d384df1ab6181c22b84e90b410136000858b00962c6c0268a71148a433c4748bf51cb232dc4d087ed07560f3c1eb82010a6231842d4404d8b16012c58d804d148e2fdc108404d814a137a025c019144228640c58a1f10a62fd44d087ed18fa031c45082d480930eac6cb83408087156c284403f92c62852019cedf188900c620183208057006453d80278c2e171a010c00105c61c0200fc05f1455006e74b80e280330c4c000400387ca20ca000c00100060aa2006c40d1d91001e52d89c1020a283a000c003019200340038b6b0b1a006400f804900021a9c010845f0056000c00f80070b1a117c5b5858b00350086024800116d6000c37684b70dea130c375874f0135007e00c80070b1a003400f8021004e0dcc092821c804f2dac00086a7221a00aa00fc007023a003200cc0070b1a2dac006801f0032012400086a7004e117c015c003015628e41d18a5b171e1bb46c8808b012d009e00c800700062dac090815d058100660068007023a007c2c68b6b00060e8c0308018803f001c2c68b6b000600340108049003d0086003858d16d6000c006806306e6007e00080f7003305545254017940a15f450140118cd61034400400d802e001c5b5858d001a00440018917141e) (q (ReplayFast.packedGroup 6 0xec01c8181023e02bc024817f030e0c1c5ab8aaf1dbe3c5c6c1829d10ba05ec39a87da8093003c01d86f101c90036000801f0076003c07b8e37023e02bc5c886cb0af20534025800d013e05fc0c38307018a02cc7228b571dbe012204fc00100aa03dc6af90dd0b3601e2025c11f009605fc5cb8aaf0b5638aa01dc01f017e02bc01d809f01be086c71b80df014f137c050c0bf023e2e4471581bf014d027e00f803b1c6e047c057800f013e02fc328861301ea2cac34a824f0fb5027e05f804b013b09c40bf404b80021bec071403b803e047c007804b0126047c01d88008127000420181871f3e0df484c8b29048e03bc0588953018207ea046c15708ba10ca025c01f023e02bc00782670ca2012c68d817e809700041be8467019900ee2c581be8047000437b8cc8803f0064046803b001e007c050809316d61bb43a78139144a027450780a5004628e4543804b1495027615e8000800f001c549408d811a3eec000808d003e2c3c1e785b3010d024e01d80d0811b02d401dc811011a1bb4007801f011a1bc401d86cb0e9e1afc23886170b4202ea046c03b001e028400f806980021bc4668833280c700041be805500a61bc404f82d1173e0b8202bc0190fda0aec2d4405580021bc4664403b8002003c01d801e80a3000401dcc2520361bc405b806f01ce15ba01cc6f1016e081c4d4849a803f00ec5b5801f007100ee01d801f089e0004050803b003e13c41e7800f0b163efc02a837d00a20abc7bb904320ae02142108fc880ab0d6401dc00f003e00ec015805500b61fac1eb83d904da077c86781c50d2a07440968cb70126055a01dc0a100c6099c00f805b001e1b2c3f486210c3e09b401587eb079e0f5c02881570b160d84006803b00ad018e00780a1095d0146000807100a1015e0628a0c80a300041be90d71eee07bc06080511f2628cc4eb84371375014651b89bf086e276a015c05b04da0a7c3f581891446287c34a81d100d1007e00f80a100ae06ec015800f00a21eb43738b032031014600f802b001e014439286cb01a9015e050801f00a2015c51c861712b6292a02bc0010056003c00f8057065212da02bc0010e8222f420980890f5e01b4288874912220a54380807e8057028400f80510b1613cc525401f803e003c40880510e4a0284365802b04de002402b8a2f0442295202bca2d14a204fc520402b803e0284007881100a21b2c04686ed0c2e0c7c4918a7b147e29843ae85c1095a018c5c680ad09f5007e02888110b16007c00786cb0c2e1bb404e80bb0eb61d740db860700ae018200fc58b1022014419e800f0d961bb400f86170fda0aac05d81b70c0e015c01540bb811a2942028cb6b00a2034205acb6b01a101465b587250142003c26f826700a202d43a7883f01ba03c40ba80a116de1fac07c8a2b14f6294451f89e3138e298450a83d71f462f140238c1b034a02ea07cc00f0d96005c062833e81bb000441f805306fa0b8403e80dc816b137c050800f00a21e6c3a2874701a602d2028c0010142003c1c886fd05f614d480d83dd107e1da407c805120f63c944d48ae309de0c9207cc0011a1e081419940f19e520002062c30702a1028600080f9001e028406280f70dea0c44078800b09822dac07d80fd0fd2187452540fd80021d3c0e48a5b141e1b04238820d05622e843f384a50b422ad207dc00106221bd45b584c302ee07fc3758fbb184d03e6000800f01420314078800b096e2dac26186ff00722dac3d68bab0dda1cfc5bd40f180322dac09c86ec81d3095c00040e58002038e1be81f881bb094c19940d780020ccc1028eb881ab08c454940d380020b9467380cf894e4262066c58b04a6021a062c0a101a102de7ba8000807713e401d40a19022000400786fb014202dc005910d01a6031406680cf0622035c00b80dd01aa2e7452840dd860e29848af8a5923823c1427c867e802f005c50a40d78df61e6c1038db30ec615ec39f89111a2a138c17940cf819e035453d8a1514a2077c78040d5a39e005a069c0010142003c05b86fb09863b5c069817706221bac38f8ba081a7016c37684de816f2ce402787b300f1013e000846716720b5c37d837d0b0e1764027827715360f32050c001001e1bec07b80a10016162c88680c5019a033c05b80f9060e473c5678e8514f6101c72c80d3053e016c54686290fd61a540b783a904021ce439d85570755034e4c2821f0f362f6c37440b78002003c07b80a10b16002c88680c5019e033426886cb142a28245b38e9723823d0472c83490a7e08043c78b610ab621b443d80b70b8a0bb425181271b0a272a067ca6114aa281432f8e97196e3d0472c84091dbe08042d840cd938e26bc5cb89b6818b0cfc51540a1800203dc37d80a1079e406c3f585830e9e016c3cd8d5c8143000423386fb06fa161c07b869121ae072c10c82b5036901fe000837f055d003e03f80c9018a028403f800f16d60334376910d0d4e2dac30b8b0f0556289472c803314fe292c50785a1060e2bec1d0403380022dac1be8b730b2203bc01940cd801e0334050807f0b1612da066c00116d62dcc07784ea818b01fc0078b6b018a289458d8a7f0dda016c39286171cb22c3c52582ab1d1a16842988157041e22a42678191061a17241d7845b20390316007807f014202ac5b58a251636185c72c86ed161e) (ReplayFast.packedGroup 6 0x48400a8038803f00040078011003e002c5b586170dda0a7c3a7881103763fa417880b8803f030c000400f801a0084007801e8043005406480150242008401cc011006302945b54021801a003c051801f8022204445d401590220042007c001002200341b18b73003e00543f98011006200840074031802220440648011047a108c01c8173207200ae4088b6b0c2e066a010c011102202aa00fc00100222dcc0778b6b02420444408801f014a04f200fc00116e604440778b6b0e6602ac09e401b93820ddc4ee4015800200341b182b880230344008801f001a1794025835d005600542f2804b002e0db473b4015802a0032008c01100aa0034015801f0062013c01084af0036189414f87e90e9e0f72010c011006200341b18021003e00ac05182e100a60154027805b0dda0cca029c00105f61bf41ee883f01c20754259814b1d822af2027c11f030e06fc40040318002004402a802b003e00341b1800b009e0b5c018879b00a500c6006801f0062006c02fc625053d014e37e805300be12f46d3405f80020bec37e8535203600846968e7b09da09943eb833b198e20fa029c00105f61bf429a805520f60bdc4d48053097a1d1c25087cf0a01014e27f87cf03e1013e01080868057003400f802b00ca012e71c836d02fd00c60bf836f029900ae008800d06c61dfc010c0010476388a00fc011001a414c00f811f006e119c010806311210086000836305a21e9404780710e020f3c80d89110fd62c3c61284f70e9a07f200fc0110056414c00683630062007c03c806910160004378913f165202f4234846d0c5e312a00fc031002200ac829800d003e02bc71b802108ce028406f401f806200440159053001a0d8c0258253009e08dc04a805316ae007c06e80d280a700042018a9b1651012e0008031002200ac829800d06c6119c16882e100a61e9403e8b6f004e012c40090b106663ed46bc8d2f03fa0762025c0010806033a018c001002200341b18d450062309429e40318022414c015800d006200840df846701262002018d053002900ae008800d06c606c43d284c90a99008671c83770299005604a82668023000400a802b01be0034010814d06ee38e440e80bf015e004471b821b014d00460008015001a00840a6836f02fe0ddc71c8147103a02fc349811f10a602bc65b80f313420224008876704ce104c62a80390f0e1222015c001002a051c0068021029a0ddc71c881d017e1a4c1b7811f172226840158e370972137c018402b800200540a3811f001a00840a6836f02fe0ddc71c881d1342004407f802a8043000400a80af028e0034010817f06da38e440e8963017d00860008015015e0084025404d8002012e08f810b0ab2100c59584de8043000400580970002051c05f869300160cf408f8b91004238dc25c84df134200c671581bf02462d42010c0010082002c08f80211f7e1c040df83f51f6200c4400403793c60ddc4e3401b94060dbc4da4015801a012c03a85e5012a0054025807500361a9c0068d430bca04841ae8cb71cb201cc47489a1089204bc8e0878704ce00dc02f401b801a17946a1807306ba013458d836d0036282203ac0010096005412a881d00ea01345428a2b142a258c53d4075801a01dc4d8836f13fd0136000801900e62684006812100162c6c03a8e5911d232dc16a8449110204bc1bc8453060e1024714404b802a0034025804d011a017404a8a3f055a2a1204ac451004e0ddc475408d96360c7c30b86ed004e1a245428a6114f614b43498128809b00040258015103a0134542892314c229ec349810302510136000804b103a2c6c013404b800200341b1804b04ce077c8b18a50809700040068363011a099c0268001002a012c046826700f20b8402986a7024201f404d853d0a4208dc02fcb6f1cb232dc04a86570cb6457c02f40958ae61ff43128cf2811b012c00a800d163602541338237011a0ddc4ec801b13ad025600a8267001a0d8c11b809f012a13bc27e800119ce0d941e68d591b2902560008d0d1816060a025c001103a0cf40068363012a2a1453d8a2b0d2639641d380ad0096271c0ef8a512142115c12485a2815b000400c892304aa04840208379147e220c5fd8200812b000440e8015001a0d8c04a804b01ad027e02d801f17ea268452340958032095419e800d06c604841bc88811106221c4338b1b009608dc65b8e59039e2d8409782d5040223a474b8a7080970ae40004015801a012c00a80659a8604842f2845109bd017e3f480950fd90056000804b002a003440e80770242002c26f8b1b00ca181c7f4851b00bd01de43a8e59196e02341b78a0b11e601dc504408d996e39644de88e7137601de4d0844480bf006458d8a8514f6077c50a84d314a21a4c1d38be50b5210f40f9404b8002137c2c586170fda0f3c7bb80c11ab6012647f803b804e294201cc00123860f32015c0010ba602242c1849500ed007e02d8e59053e1fac0ef862522f218a41eb8cb711fe023200ac0010032003451088f7145600541ae89ff103a2e1450f8693134204c42a3858b005633fc50c818b0a3a1c9416a80c6802b0cf402f84de801b007c06488110019003e715800116d623245b9400d803e032400f811f001e00ec378800d007200540c38b2a802b000400f800f002a33443bf8e2b086a2d2201cc01f001e))) (q (ReplayFast.packedGroup 6 0xe000800b001a000c004802f2342455401a840314b60104330805302ca099c0748332805f000c5494009801a000401780350076000c004403b866601e403281cc806b137c0018fe900670044525402f805e167c016402f80062a4c001802f0066296c1b38a4a806700bc000800d00ca006a017c001005e167c005800d008201940318071011a01cc02c402f80060b0200ec01d001a0194017401d801600342c5801d0eda1dfc804807300f20d4c660402b80da00ec0354021806a1c2404f86bd0f02015403a401d89be1dfc2d6801d00f603b47b640038002003403280030042002c886802b0b3e00b42cf801700662a145468a610bfe0d12019c59f023615f455183be805b0034020800b066e0232015c0030022137a010c003001a007c008c00b221a00341d2803e80070004006806500164434010802d000600cc1338011004e0be2008c00d00020194010802d0066099c001800b221a0174051802b002100ce000800d00ca0084017c58b005900ae023800b221a009c0e08a8501162a32010c00b221a0084528800d004e007a010c0010b160034032802f00370034030804100160214031841720aa208c048835e801f07bc007804e8007002c00683a5138e26f412e89be8003000c06488110006006c0c0811f000238dc5c8800d074a02a400180bf0002008404e800d0082049401e401b80360342010c003023e051c010801b030206a400180bf0d26047c00683a517a23edc47c8cc503b9008600180c880371c94001811f000238dc05f84dd003500060058003029a00341338001004205fc2c58f1f1c550086047800c802b06fc60d4003804200540228002802b00340018015004200ac5b580a10f5a021c1058cad0b6e10c42aa40219022000e0108003149600cc02f403d8016003482a90cd00c603ac455804c8067000c0108097001a0054018c04106660a4c47a8cc10a321df41cd4029801a010400580630aed008613380290b160084005800d0082018c042841716da22ac1cf4029802a00a402d858b0062008413340318016003401890571f3e01fc2158fc900fa32ec0254029802a162c1338021004b00342c5800b010e0a4c1238253069a064c01e84288043000c004c00b000d000e001800900b61fac14f81c50042433a004c01500061b2c00687250092007c0148a5100122902001c00300b60d2a00ac02500560052012c033002a0094022c04514950096006801500820092019c811002900b600683a514a200b45234015801a0054019808f022a2c6c63b805b001a0e943f487eb074e07440c48076802b00540338069012f00a4525406980ce002c00a800d0066023c2c5800680cf0054549800d00820ccc66088f5080614643ff878715c900560018049002a002c00683a5005226d45288a450c62291c5208ffd10a6041403340498006137c0148048800700cc006858f014a302c16287e90e9e218403e8069012e110400140a58082020c20d838e8147009c4f1408f808243344558084808b00a45b54033801a002c05180450066035c014c61d00521fa2030c4190522023a014c61d001a0e943f685a1055600a4298806081470034000c04100660002050c7ad0605000645c800080f701ec000409f964e000204dc15f000102660e38000812f076c00040958ade000200cc01907d5024e9058000811f3bbc000408d9eee0002044cf9d0001021686b8000810704ec0004081965a000203ec085000101e67de800080ef00642a24075a23a0002039c081000101c61f6800080d73dac000406992a60002032cb170001018e1be800080ab039c000405395620002027c3390001013619d800080970cd4000404187c6000201ec32d000100ee10a800080730834000403584260002019c391000100c61bf8000805f00040e68fbd010d008600c86950fd2062400683a51e16074401e401f866600040f0829311ea3da43b381e68017000400683e30726002c76986710caa0cd403580d9003e2dac4088b2d083a05c477781d30332115200fc001003e00345d88e3707260f8c19a80c11ab6008200fc001072600341f1833501822ec40908021003e3a3447f40218002002c00686710665004600683a5147e273c51a8427146d002e008800b01910046000800d1762002c090803101a2002e000800d17620e4c4088011017e002c00080df1c6e00341f1821b0036060406581ef0ace0cea00dc001001a0f8c26f81e1006a41540bf400b80020034408811f074a002c19e8f4b08ce38ac0df81471bce17043fe8801035a1e542ee4011800200344088bb10242004400683a5003600545b7801f8c0e00ea00dc01900b60a7c263826d219e427c0c491790d2a0e9c5fd854480230004006801107262ec41f1800b082e0fb4233801b198220fc19a802f2351006e00c8b1b001a0e9402d829f18ee1fac86781d1031200f2008c001001a2ec409080410022204400d80bf02fe037c01a821b09bd006e006804500be020c00ac001001a0f8c0f082be802300040068bb100820f8c0228121024a204402681ab20aa078402f400f8b860002006c00d001e0054008881100350056000800f00222dac0068015003e0264025401f801a003c00f801110223d6a00fc011002a00cc0008015001a0d8c3dd40158002003c0088b6b001a00540258b7301de044409e4015803e) (q (ReplayFast.packedGroup 4 0x2044001c0030192000c00280070002003c0bf8e37023e2e4400683a500260604054800b029a137c00a8e2a801f000c0648003000a001c0a3811f00020034032819d0086007a003c02d000b000c0008005002e0322002c0030192000c000811f04ce001c00281a918a900160a3800d00ca38e40bf82290082002c24581cd1caa01e40078004800f099c0018001001a047c20b80710f0231543c380990351000e003800300020026005800d00ca00b46a1400780060d8c000800b001a001c13380090126350c01280228013000c13380070b3e0004005800d00ca00dc6a1801d0036296c8a38b5a800f000c000800b001a0e94010803701b6350a001c0090006001c36580110175008e011804100c6105c038808d010a00ac5b684f5007240b48c1829708aa0f240d98170802f003402086f1184a02dc03780550129001e0018001000e002454985df14a10026001800100a20342003c4df0052001c00590ea800f000c13384df0052001c00b800b023600242be8657196100260f2800b0002443400683a51482063c5fa874f0eb2312c2388056800f00bc00080030012002c00680290026001a017c00300620032009c023040e1bc43b1879b0e7e15ec04d87450dd22c545538298801300343bf80790526091404180130082165c47a818d0111) (ReplayFast.packedGroup 2 0x300020aa2001c8110002001c0028003004e0942003c003000a000412882671972189426f83090031001600082d8800705e4000c001000a0322000c001000e00240018b6b000a00ca003c58b001a000c002808102a62dac1208a5a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h48 h52 h56 h58 h59 h61 h96 h105 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z4065,Z868,Z868⟩,Z1526,(R u105 Z2307 105)⟩,⟨⟨(R u71 Z302 71),Z3581,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z4155,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,(R Z2432 u112 112)⟩,⟨⟨Z495,Z3918,Z495,Z495⟩,(R u57 Z1223 57),Z1851,Z2682⟩,⟨⟨(R u6 Z647 6),Z3992,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1404,Z2043,Z2801⟩⟩,⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨Z900,Z4084,Z900,Z900⟩,(R u96 Z1566 96),Z2339⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3642,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1069 6),Z1744,(R u57 Z2505 57)⟩,⟨⟨Z527,Z3936,Z527,Z527⟩,Z1286,Z1905,Z2698⟩,⟨⟨(R u7 Z691 7),Z4010,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1420 96),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3384,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z4113,Z933,Z933⟩,(R u128 (R u96 Z1620 96) 128),(R Z2376 u112 112)⟩,⟨⟨Z421,Z3811,Z421,Z421⟩,(R u7 Z1113 7),Z1778,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z567,Z3955,Z567,Z567⟩,Z1333,(R u70 Z1947 70),Z2730⟩,⟨⟨(R u71 Z729 71),(R Z4028 u56 56),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2856⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3470,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z4131,Z978,Z978⟩,(R u1 Z1656 1),Z2394⟩,⟨⟨Z459,Z3900,Z459,Z459⟩,(R u71 Z1152 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨Z610,Z3973,Z610,Z610⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z1991 71),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z806 1),Z4046,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1505 u32 32),Z2264,(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3263 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z876,Z4070,Z876,Z876⟩,Z1547,(R u105 Z2315 105)⟩,⟨⟨(R u71 Z310 71),Z3598,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1718,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,(R u57 Z1231 57),(R Z1874 u5 5),Z2686⟩,⟨⟨(R u6 Z653 6),Z3996,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1408 96),(R Z2062 u112 112),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3327,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z4088,Z907,Z907⟩,Z1571,(R u48 Z2343 48)⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1076 6),Z1749,Z2547⟩,⟨⟨Z538,Z3941,Z538,Z538⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1918 6),Z2703⟩,⟨⟨(R u7 Z700 7),Z4014,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1430,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2840⟩⟩,⟨⟨⟨Z162,Z3390,Z162,Z162⟩,⟨Z942,Z4118,Z942,Z942⟩,(R u96 Z1627 96),(R Z2381 u112 112)⟩,⟨⟨Z431,Z3818,Z431,Z431⟩,(R u7 Z1122 7),Z1789,(R Z2593 u122 122)⟩,⟨⟨Z575,Z3959,Z575,Z575⟩,(R (R Z1344 u59 59) u155 155),Z1952,(R Z2750 u125 125)⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,(R Z1478 u125 125),(R u105 Z2207 105),(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3489,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,(R Z4136 u56 56),Z984,Z984⟩,(R u105 (R u65 Z1675 65) 105),Z2399⟩,⟨⟨Z468,Z3904,Z468,Z468⟩,Z1158,Z1829,(R Z2643 u113 113)⟩,⟨⟨Z619,Z3977,Z619,Z619⟩,Z1379,(R u71 Z1999 71),Z2783⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1511 96),(R Z2271 u112 112),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u96 Z3299 96) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z4074,Z884,Z884⟩,Z1553,Z2329⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3609,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,(R Z4163 u56 56),Z1045,Z1045⟩,Z1725,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z510,Z3928,Z510,Z510⟩,Z1237,Z1881,Z2690⟩,⟨⟨(R u70 Z668 70),Z4002,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1412 96),(R u121 (R u105 Z2100 105) 121),Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3353,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z4104,Z919,Z919⟩,Z1576,Z2354⟩,⟨⟨(R u1 Z385 1),Z3689,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1091 70),Z1760,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3945,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1316 u89 89),(R u6 Z1924 6),Z2710⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1439,(R u105 Z2150 105),Z2845⟩⟩,⟨⟨⟨Z189,Z3417,Z189,Z189⟩,⟨Z949,Z4122,Z949,Z949⟩,(R u128 (R u96 Z1632 96) 128),(R u48 Z2385 48)⟩,⟨⟨Z440,Z3825,Z440,Z440⟩,(R u7 Z1129 7),Z1799,Z2613⟩,⟨⟨Z579,Z3965,Z579,Z579⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1968 7),Z2758⟩,⟨⟨(R u96 Z768 96),Z4037,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1486,(R Z2221 u123 123),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3505,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4147,Z998,Z998⟩,Z1693,Z2421⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,Z1196,Z1837,Z2674⟩,⟨⟨(R Z628 u69 69),Z3982,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R u71 Z2004 71),Z2787⟩,⟨⟨Z847,Z4056,Z847,Z847⟩,Z1516,Z2280,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3311 u112 112) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,Z4079,Z894,Z894⟩,(R u96 Z1562 96),(R u48 Z2333 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3632,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4167,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨Z521,(R Z3932 u56 56),Z521,Z521⟩,Z1275,Z1892,Z2694⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1416,(R u121 (R u105 Z2107 105) 121),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3376,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,(R Z4109 u56 56),Z926,Z926⟩,(R u96 Z1614 96),Z2363⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3756,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u70 Z1102 70),Z1773,Z2579⟩,⟨⟨Z557,Z3949,Z557,Z557⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1940 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1452 u61 61) u157 157),(R Z2169 u122 122),Z2850⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3441,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4127,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1644 1),(R u48 Z2389 48)⟩,⟨⟨Z450,Z3895,Z450,Z450⟩,(R u71 Z1144 71),Z1812,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z599,Z3969,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1976 7),Z2762⟩,⟨⟨Z792,Z4042,Z792,Z792⟩,Z1491,Z2257,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3545,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,Z4151,Z1002,Z1002⟩,Z1699,Z2427⟩,⟨⟨Z484,Z3912,Z484,Z484⟩,(R u96 Z1204 96),Z1847,Z2678⟩,⟨⟨(R u6 Z638 6),Z3986,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1396 u32 32),(R u48 Z2016 48),Z2792⟩,⟨⟨Z858,Z4060,Z858,Z858⟩,(R u96 Z1520 96),(R (R (R Z2301 u41 41) u61 61) u173 173),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3245 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z4066,Z872,Z872⟩,Z1534,(R u105 Z2309 105)⟩,⟨⟨(R u71 Z303 71),Z3582,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z4156,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1710,(R Z2433 u112 112)⟩,⟨⟨Z496,Z3919,Z496,Z496⟩,(R u57 Z1225 57),Z1852,Z2683⟩,⟨⟨(R u6 Z648 6),Z3993,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1405,Z2049,Z2803⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z4085,Z902,Z902⟩,(R u96 Z1567 96),(R u48 Z2340 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3644,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1071 6),Z1745,(R u57 Z2506 57)⟩,⟨⟨Z528,Z3937,Z528,Z528⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1912 6),Z2699⟩,⟨⟨(R u7 Z694 7),Z4011,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1421,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3385,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4114,Z935,Z935⟩,(R u128 (R u96 Z1622 96) 128),(R Z2377 u112 112)⟩,⟨⟨Z424,Z3813,Z424,Z424⟩,(R u7 Z1116 7),Z1780,(R Z2590 u113 113)⟩,⟨⟨Z568,Z3956,Z568,Z568⟩,Z1334,(R u70 Z1949 70),Z2736⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2857⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3471,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z4133,Z979,Z979⟩,(R (R Z1661 u41 41) u161 161),Z2395⟩,⟨⟨Z460,Z3901,Z460,Z460⟩,(R u71 Z1153 71),Z1826,Z2639⟩,⟨⟨Z612,Z3974,Z612,Z612⟩,Z1375,(R u71 Z1993 71),Z2780⟩,⟨⟨(R u1 Z811 1),Z4047,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1508 96),Z2265,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3292 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z878,Z4071,Z878,Z878⟩,Z1549,Z2317⟩,⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z4160,Z1039,Z1039⟩,Z1720,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z504,Z3925,Z504,Z504⟩,(R u57 Z1232 57),(R Z1875 u5 5),Z2687⟩,⟨⟨(R u70 Z661 70),Z3997,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,(R u121 (R u105 Z2093 105) 121),Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z4089,Z911,Z911⟩,Z1572,(R u48 Z2345 48)⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1077 6),Z1751,Z2548⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3942,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1920 6),Z2704⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1431,(R u105 Z2145 105),Z2841⟩⟩,⟨⟨⟨Z163,Z3412,Z163,Z163⟩,⟨Z945,(R Z4119 u56 56),Z945,Z945⟩,(R u128 (R u96 Z1628 96) 128),Z2382⟩,⟨⟨Z433,Z3820,Z433,Z433⟩,(R u7 Z1124 7),Z1794,Z2594⟩,⟨⟨Z576,Z3960,Z576,Z576⟩,(R (R Z1345 u59 59) u155 155),Z1958,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u48 Z746 48),Z4033,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2209 105),(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3491,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4137,Z986,Z986⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z469,Z3905,Z469,Z469⟩,Z1163,Z1830,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z622,Z3978,Z622,Z622⟩,Z1383,(R u71 Z2000 71),Z2784⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R Z2272 u112 112),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u96 Z3303 96) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z4075,Z886,Z886⟩,(R Z1555 u32 32),(R u48 Z2330 48)⟩,⟨⟨Z315,Z3610,Z315,Z315⟩,⟨Z1048,(R Z4164 u56 56),Z1048,Z1048⟩,Z1727,(R u57 Z2490 57)⟩,⟨⟨Z512,Z3929,Z512,Z512⟩,Z1269,Z1884,Z2691⟩,⟨⟨(R u70 Z670 70),Z4003,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1413 96),(R u121 (R u105 Z2102 105) 121),Z2823⟩⟩,⟨⟨⟨Z88,Z3372,Z88,Z88⟩,⟨Z921,Z4106,Z921,Z921⟩,Z1578,Z2360⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3690,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u70 Z1093 70),Z1763,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z554,Z3946,Z554,Z554⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1925 6),Z2712⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,(R u105 Z2152 105),Z2846⟩⟩,⟨⟨⟨Z190,Z3424,Z190,Z190⟩,⟨Z950,Z4123,Z950,Z950⟩,(R u128 (R u96 Z1633 96) 128),(R u48 Z2386 48)⟩,⟨⟨Z442,Z3854,Z442,Z442⟩,(R u7 Z1130 7),Z1800,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z580,Z3966,Z580,Z580⟩,Z1353,(R u7 Z1971 7),Z2759⟩,⟨⟨(R u96 Z771 96),Z4038,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1487,Z2251,Z2901⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3517,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z4148,Z999,Z999⟩,Z1695,Z2422⟩,⟨⟨Z478,Z3909,Z478,Z478⟩,(R u96 Z1198 96),Z1839,Z2675⟩,⟨⟨(R Z631 u69 69),Z3983,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1390,Z2005,Z2788⟩,⟨⟨Z849,Z4057,Z849,Z849⟩,Z1517,(R (R (R Z2297 u41 41) u61 61) u173 173),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z4080,Z896,Z896⟩,(R u96 Z1563 96),Z2334⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3633,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1057,Z1736,(R u57 Z2499 57)⟩,⟨⟨Z522,Z3933,Z522,Z522⟩,Z1277,Z1895,Z2695⟩,⟨⟨(R u70 Z679 70),(R Z4007 u56 56),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1417,(R u121 (R u105 Z2109 105) 121),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3378,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z4110,Z928,Z928⟩,(R u96 Z1615 96),Z2365⟩,⟨⟨(R u65 Z405 65),Z3769,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1774,Z2580⟩,⟨⟨Z560,Z3950,Z560,Z560⟩,(R Z1321 u122 122),(R u70 Z1941 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),Z4025,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),Z2170,Z2853⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3443,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u52 52) u148 148),(R Z4128 u56 56),(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1647 1),(R u48 Z2390 48)⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,(R u71 Z1146 71),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3970,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1977 7),Z2770⟩,⟨⟨(R u1 Z795 1),Z4043,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2258,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3546,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4152,Z1003,Z1003⟩,Z1701,(R Z2429 u112 112)⟩,⟨⟨Z487,Z3915,Z487,Z487⟩,(R u96 Z1207 96),Z1848,Z2679⟩,⟨⟨(R u6 Z641 6),Z3987,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1400 u32 32),(R u48 Z2022 48),Z2796⟩,⟨⟨Z860,Z4061,Z860,Z860⟩,(R u96 Z1522 96),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3246 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z4067,Z873,Z873⟩,Z1545,Z2311⟩,⟨⟨(R u71 Z308 71),Z3585,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z4157,Z1032,Z1032⟩,Z1715,(R u48 Z2439 48)⟩,⟨⟨Z500,Z3920,Z500,Z500⟩,(R u57 Z1226 57),Z1860,Z2684⟩,⟨⟨(R u6 Z650 6),Z3994,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1406 96),(R Z2059 u112 112),Z2805⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3323,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,(R Z4086 u56 56),Z903,Z903⟩,(R u96 Z1569 96),(R u48 Z2341 48)⟩,⟨⟨Z368,Z3645,Z368,Z368⟩,(R u6 Z1073 6),Z1746,Z2511⟩,⟨⟨Z529,Z3938,Z529,Z529⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1914 6),Z2700⟩,⟨⟨(R u7 Z695 7),Z4012,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2838⟩⟩,⟨⟨⟨Z141,Z3386,Z141,Z141⟩,⟨Z937,Z4116,Z937,Z937⟩,(R u128 (R u96 Z1623 96) 128),(R Z2378 u112 112)⟩,⟨⟨Z425,Z3816,Z425,Z425⟩,(R u7 Z1118 7),Z1784,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z569,Z3957,Z569,Z569⟩,Z1336,(R u70 Z1950 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3472,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z4134,Z980,Z980⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z463,Z3902,Z463,Z463⟩,(R u71 Z1155 71),Z1827,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z616,Z3975,Z616,Z616⟩,Z1377,(R u71 Z1994 71),Z2781⟩,⟨⟨(R Z814 u145 145),Z4048,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1509 96),Z2269,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R u96 Z3294 96) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,Z4072,Z880,Z880⟩,Z1550,(R u105 Z2320 105)⟩,⟨⟨(R u71 Z312 71),Z3603,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z4161,Z1041,Z1041⟩,Z1721,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z506,Z3926,Z506,Z506⟩,(R u57 Z1234 57),(R Z1876 u5 5),Z2688⟩,⟨⟨(R u70 Z664 70),Z3998,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,(R u121 (R u105 Z2096 105) 121),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3351,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z4102,Z913,Z913⟩,Z1573,Z2346⟩,⟨⟨(R u1 Z379 1),Z3665,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1086 70),Z1752,Z2551⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3943,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1306,(R u6 Z1921 6),Z2706⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1433,(R u105 Z2147 105),Z2843⟩⟩,⟨⟨⟨Z187,Z3413,Z187,Z187⟩,⟨Z947,Z4120,Z947,Z947⟩,(R u128 (R u96 Z1629 96) 128),(R u48 Z2383 48)⟩,⟨⟨Z434,Z3823,Z434,Z434⟩,(R u7 Z1126 7),Z1796,Z2606⟩,⟨⟨Z577,Z3961,Z577,Z577⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1965 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u48 Z752 48),Z4034,(R u48 Z752 48),(R u48 Z752 48)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2211 105),(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3500,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4138,Z990,Z990⟩,(R u105 (R u65 Z1681 65) 105),Z2419⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,(R (R Z1187 u32 32) u56 56),Z1832,(R Z2645 u123 123)⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1384,(R u71 Z2002 71),Z2785⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4053,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,(R Z2274 u112 112),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R u96 Z3305 96) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z4076,Z889,Z889⟩,(R Z1558 u32 32),(R u48 Z2331 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3611,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4165,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,(R u57 Z2493 57)⟩,⟨⟨Z516,Z3930,Z516,Z516⟩,Z1272,Z1886,Z2692⟩,⟨⟨(R u70 Z673 70),Z4004,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1414 96),(R u121 (R u105 Z2104 105) 121),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3373,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z4107,Z924,Z924⟩,Z1579,Z2361⟩,⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),Z1768,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z555,Z3947,Z555,Z555⟩,(R (R Z1318 u89 89) u122 122),(R u70 Z1935 70),Z2713⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),Z2158,Z2847⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3425,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4125,Z951,Z951⟩,(R u96 Z1634 96),(R u48 Z2387 48)⟩,⟨⟨Z443,Z3866,Z443,Z443⟩,(R u71 Z1139 71),Z1803,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z590,Z3967,Z590,Z590⟩,Z1356,(R u7 Z1973 7),Z2760⟩,⟨⟨(R u96 Z777 96),Z4039,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1488,Z2252,(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3519,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1000,(R Z4149 u56 56),Z1000,Z1000⟩,Z1696,Z2424⟩,⟨⟨Z480,Z3910,Z480,Z480⟩,(R u96 Z1200 96),Z1841,Z2676⟩,⟨⟨Z633,Z3984,Z633,Z633⟩,Z1391,Z2011,Z2790⟩,⟨⟨Z854,Z4058,Z854,Z854⟩,(R u96 Z1518 96),(R (R (R Z2299 u41 41) u61 61) u173 173),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z4081,Z897,Z897⟩,(R u96 Z1564 96),Z2335⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3635,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1065 6),Z1741,(R u57 Z2502 57)⟩,⟨⟨Z524,Z3934,Z524,Z524⟩,Z1280,(R Z1900 u69 69),Z2696⟩,⟨⟨Z682,(R Z4008 u56 56),Z682,Z682⟩,(R u96 Z1418 96),(R u105 Z2112 105),Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z4111,Z929,Z929⟩,(R u96 Z1616 96),Z2372⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3773,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1105,Z1775,Z2583⟩,⟨⟨Z564,Z3951,Z564,Z564⟩,Z1322,(R u70 Z1944 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z726 71),Z4026,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),Z2188,Z2854⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4129,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1650 1),(R u48 Z2392 48)⟩,⟨⟨Z453,Z3897,Z453,Z453⟩,(R u71 Z1148 71),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2626⟩,⟨⟨(R Z602 u5 5),(R Z3971 u56 56),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1978 7),Z2771⟩,⟨⟨(R u1 Z802 1),(R Z4044 u56 56),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1500,Z2259,Z3052⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z4153,Z1004,Z1004⟩,Z1704,(R Z2430 u112 112)⟩,⟨⟨Z490,Z3916,Z490,Z490⟩,Z1212,Z1849,Z2680⟩,⟨⟨(R u6 Z642 6),Z3988,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1402 96),(R Z2034 u56 56),Z2797⟩,⟨⟨Z863,Z4062,Z863,Z863⟩,(R u96 Z1523 96),Z2304,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3247 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z4068,Z875,Z875⟩,Z1546,(R u105 Z2313 105)⟩,⟨⟨(R u71 Z309 71),Z3586,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,(R Z4158 u56 56),Z1035,Z1035⟩,Z1716,(R u48 Z2450 48)⟩,⟨⟨Z501,Z3921,Z501,Z501⟩,(R u57 Z1229 57),Z1869,Z2685⟩,⟨⟨(R u6 Z651 6),Z3995,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1407 96),(R Z2061 u112 112),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3325,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z4087,Z905,Z905⟩,(R u96 Z1570 96),(R u48 Z2342 48)⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1074 6),Z1748,Z2541⟩,⟨⟨Z532,Z3940,Z532,Z532⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1915 6),Z2701⟩,⟨⟨(R u7 Z697 7),Z4013,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1429,(R (R (R Z2142 u41 41) u58 58) u170 170),Z2839⟩⟩,⟨⟨⟨Z161,Z3388,Z161,Z161⟩,⟨Z939,Z4117,Z939,Z939⟩,(R u128 (R u96 Z1626 96) 128),(R Z2379 u112 112)⟩,⟨⟨Z428,Z3817,Z428,Z428⟩,(R u7 Z1120 7),Z1786,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z574,Z3958,Z574,Z574⟩,Z1339,(R u70 Z1951 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,(R (R Z1477 u89 89) u125 125),(R u105 Z2200 105),Z2888⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3473,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z4135,Z981,Z981⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z466,Z3903,Z466,Z466⟩,(R u71 Z1156 71),Z1828,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z618,Z3976,Z618,Z618⟩,Z1378,(R u71 Z1997 71),Z2782⟩,⟨⟨(R u65 Z821 65),Z4049,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1510 96),(R Z2270 u112 112),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R u96 Z3297 96) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z4073 u56 56),Z882,Z882⟩,Z1552,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3608,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,(R Z4162 u56 56),Z1043,Z1043⟩,Z1722,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z507,Z3927,Z507,Z507⟩,(R u57 Z1235 57),Z1880,Z2689⟩,⟨⟨(R u70 Z667 70),Z4001,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,(R u121 (R u105 Z2098 105) 121),Z2820⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3352,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z4103,Z916,Z916⟩,Z1575,Z2348⟩,⟨⟨(R u1 Z382 1),Z3670,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1089 70),Z1754,Z2560⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3944,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1312,(R u6 Z1923 6),Z2707⟩,⟨⟨(R u7 Z704 7),Z4017,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1434,(R u105 Z2148 105),Z2844⟩⟩,⟨⟨⟨Z188,Z3415,Z188,Z188⟩,⟨Z948,Z4121,Z948,Z948⟩,(R u128 (R u96 Z1631 96) 128),(R u48 Z2384 48)⟩,⟨⟨Z437,Z3824,Z437,Z437⟩,(R u7 Z1127 7),Z1798,Z2607⟩,⟨⟨Z578,Z3962,Z578,Z578⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1967 7),Z2753⟩,⟨⟨(R Z760 u32 32),Z4036,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,Z2214,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3501,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z993,Z4139,Z993,Z993⟩,(R u105 (R u65 Z1684 65) 105),Z2420⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,(R u96 Z1194 96),Z1833,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3981,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,(R u71 Z2003 71),Z2786⟩,⟨⟨Z845,Z4054,Z845,Z845⟩,Z1514,Z2276,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u128 (R u96 Z3308 96) 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,Z4078,Z892,Z892⟩,(R u96 Z1561 96),(R u48 Z2332 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3613,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z519,(R Z3931 u56 56),Z519,Z519⟩,Z1274,Z1890,Z2693⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1415,(R u121 (R u105 Z2106 105) 121),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3375,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z4108,Z925,Z925⟩,Z1586,Z2362⟩,⟨⟨(R u65 Z399 65),Z3749,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1769,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z556,Z3948,Z556,Z556⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1938 70),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),Z2161,Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3427,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z972 u148 148),Z4126,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1640,(R u48 Z2388 48)⟩,⟨⟨Z448,Z3868,Z448,Z448⟩,(R u71 Z1142 71),Z1806,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z596,Z3968,Z596,Z596⟩,Z1365,(R u7 Z1974 7),Z2761⟩,⟨⟨(R Z787 u112 112),Z4041,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1490,Z2253,Z2908⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4150,Z1001,Z1001⟩,Z1698,Z2425⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,Z1202,Z1846,Z2677⟩,⟨⟨(R u6 Z635 6),Z3985,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,(R u48 Z2013 48),Z2791⟩,⟨⟨Z856,(R Z4059 u56 56),Z856,Z856⟩,(R u96 Z1519 96),(R (R Z2300 u61 61) u173 173),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4083,Z898,Z898⟩,(R u96 Z1565 96),Z2337⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3641,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1067 6),Z1743,(R u57 Z2503 57)⟩,⟨⟨Z526,Z3935,Z526,Z526⟩,Z1281,(R Z1901 u69 69),Z2697⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R u96 Z1419 96),Z2117,Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3382,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z4112,Z931,Z931⟩,(R u128 (R u96 Z1617 96) 128),Z2374⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3810,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1110,Z1777,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z566,Z3952,Z566,Z566⟩,Z1327,(R u70 Z1946 70),Z2729⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2855⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3469,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4130,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1653 1),Z2393⟩,⟨⟨Z457,Z3898,Z457,Z457⟩,(R u71 Z1150 71),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2627⟩,⟨⟨Z609,(R Z3972 u56 56),Z609,Z609⟩,(R Z1373 u123 123),(R u71 Z1988 71),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1502 u32 32),Z2263,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3555,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),(R Z4154 u56 56),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,(R Z2431 u112 112)⟩,⟨⟨Z493,Z3917,Z493,Z493⟩,(R u57 Z1220 57),Z1850,Z2681⟩,⟨⟨(R u6 Z644 6),Z3991,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,Z2038,Z2800⟩,⟨⟨Z866,Z4063,Z866,Z866⟩,Z1525,Z2306,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
