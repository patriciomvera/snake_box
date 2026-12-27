import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2446606 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3260747) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 5302181955) (lf 59930162520133)) (node (node (lf 810733705035423890) (lf 3252619) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751766697) (lf 14832771277) (lf 15906726117)) (node (lf 10805813397) (lf 35738222026805) (lf 990910679573102740) (lf 139104060407996)) (node (lf 55528088969251) (lf 1441187619047702560) (lf 121510733455517) (lf 3424547))) (node (node (node (lf 630813) (lf 3391829) (lf 630813) (lf 630813)) (lf 4094042157) (lf 12101532530700077006856) (lf 127558718357668)) (node (node (lf 1261025489527685128) (lf 3506559) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661834773) (lf 100949364644900102929465414) (lf 9298226494919463764140)) (node (lf 6375858207) (lf 95507501207548606221221916) (lf 1008925627771322520) (lf 3219847)) (node (lf 125906229469349) (lf 9445602264933595545760) (lf 1826911) (lf 3522861))) (node (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 58829979607107) (lf 15638241481)) (node (node (lf 50031738707987) (lf 138551351017536) (lf 50031738707987) (lf 50031738707987)) (lf 170428463464486) (lf 14027448525) (lf 16040927441)) (node (lf 35736342732825) (lf 139100905971885) (lf 121510733373595) (lf 3260685)) (node (lf 11678318759) (lf 111063963566275) (lf 1843297) (lf 3522871))) (node (node (node (lf 46731190542357) (lf 3391851) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 5436448843) (lf 130857723322570)) (node (lf 1286173) (lf 32439015923739) (lf 51132995624981) (lf 811091)) (node (lf 2617548835) (lf 516155) (lf 68725718605853) (lf 3375385)) (node (lf 8560081976655523119240) (lf 117111747289283) (lf 9445746397716005191888) (lf 3359043)))) (node (node (node (node (lf 1335443) (lf 3490127) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 13893165251) (lf 57731139018789)) (node (node (lf 1677910035) (lf 3375485) (lf 1677910035) (lf 1677910035)) (lf 864788446912544936) (lf 15906611405) (lf 139104127639781)) (node (lf 14832345237) (lf 33539064504365) (lf 1630359) (lf 25636487230)) (node (lf 55528894308389) (lf 106115691421881) (lf 139103322218709) (lf 3227941))) (node (node (node (lf 1679533) (lf 3539285) (lf 1679533) (lf 1679533)) (lf 7315365933) (lf 128107668906181) (lf 7449894951)) (node (node (lf 101715631349909) (lf 1376296) (lf 101715631349909) (lf 101715631349909)) (lf 1387141674136125460) (lf 13893198023) (lf 7449960495)) (node (lf 14966595743) (lf 106115557187741) (lf 51133398278171) (lf 3350935)) (node (lf 1026919682362613922) (lf 1597507) (lf 6510338079) (lf 3309873))) (node (node (node (lf 5570224147) (lf 3424613) (lf 5570224147) (lf 5570224147)) (lf 7449485359) (lf 120410416455883) (lf 128108407095464)) (node (node (lf 102815008792731) (lf 1835104) (lf 102815008792731) (lf 102815008792731)) (lf 1396149972701069334) (lf 14027432137) (lf 15906709713)) (node (lf 10625612834976808796184) (lf 9298023808194401697948) (lf 999920078253801626) (lf 3211535)) (node (lf 57727649128485) (lf 46734412128323) (lf 1585320401457250336) (lf 3473723))) (node (node (node (lf 10182981046451145187346) (lf 3178861) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 5436448837) (lf 130857655943338)) (node (lf 6241361947) (lf 11584834534455803985946) (lf 1531274456545771540) (lf 2072701)) (node (lf 2886000675) (lf 516127) (lf 68725987057741) (lf 3490073)) (node (lf 1400875) (lf 125907840344261) (lf 9445746397715736690848) (lf 3227973)))) (node (node (node (node (lf 40134926082057) (lf 3293521) (lf 40134926082057) (lf 40134926082057)) (lf 1053937981860438178) (lf 57729796874311) (lf 13134550210374361710628)) (node (node (lf 10268893331) (lf 3473789) (lf 10268893331) (lf 10268893331)) (lf 3557187603) (lf 5436465223) (lf 139104127639725)) (node (lf 2214846487) (lf 68723570860061) (lf 14564368537) (lf 17249050849)) (node (lf 95119098552483) (lf 141300197744825) (lf 139103053717709) (lf 3424553))) (node (node (node (lf 647215) (lf 3490139) (lf 647215) (lf 647215)) (lf 12684992683) (lf 8560226109437932765320) (lf 1612349146718060582)) (node (node (lf 7969714099905612644488) (lf 1474612) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 16040714439) (lf 909359)) (node (lf 12819095703) (lf 139100906021045) (lf 50033349713947) (lf 3514795)) (node (lf 2751782947) (lf 5033746499) (lf 15101321435) (lf 3473717))) (node (node (node (lf 10403094675) (lf 3359079) (lf 10403094675) (lf 10403094675)) (lf 4228243495) (lf 129207314784459) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 1917034) (lf 120409073885339) (lf 120409073885339)) (lf 106115288604825) (lf 6107603027) (lf 17248886961)) (node (lf 106113677893785) (lf 1564735) (lf 53332555817045) (lf 3326223)) (node (lf 10920940892388331929608) (lf 55530505183301) (lf 123710025179345) (lf 3277117))) (node (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 7315497029) (lf 59930565189677)) (node (lf 4093878293) (lf 103916399583387) (lf 121510599237829) (lf 208915598639164)) (node (lf 6644129827) (lf 105565935583390) (lf 105180088500219139439820828) (lf 3244315)) (node (lf 58827831894059) (lf 1026932878649893058) (lf 6778806339) (lf 3227975)))) (node (node (node (node (lf 11275534473) (lf 3227987) (lf 11275534473) (lf 11275534473)) (lf 3020251173) (lf 57729796874249) (lf 128108474179749)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 6375989323) (lf 16980484301)) (node (lf 4228112411) (lf 68723839311917) (lf 123709622493385) (lf 141304157438144)) (node (lf 125905692565667) (lf 106115557105825) (lf 9298167940976811344028) (lf 3195179))) (node (node (node (lf 1695919) (lf 3342687) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 1663051) (lf 7047258153)) (node (node (lf 7969822190145161560200) (lf 1523770) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524820) (lf 53331750412361) (lf 16040960233)) (node (lf 1318945) (lf 106115557138589) (lf 12765561280206010400794) (lf 3227913)) (node (lf 319523) (lf 97322144410151951708749891) (lf 15101321375) (lf 3408183))) (node (node (node (lf 29138736029715) (lf 3506535) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 981897982156300482) (lf 13355938164705535475754)) (node (lf 120409073868947) (lf 105565532782744) (lf 6107586579) (lf 1071986469257216176)) (node (lf 864779649745649816) (lf 4362592303) (lf 51133398294605) (lf 3277077)) (node (lf 101716705222793) (lf 11953940561512800755778) (lf 123709890961617) (lf 3440961))) (node (node (node (lf 99516339658901) (lf 3424627) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 13758980293) (lf 68726792429613)) (node (lf 10805813403) (lf 855787295844155546) (lf 990910679573102740) (lf 140754468831452)) (node (lf 11476983971) (lf 1581121) (lf 139103322218715) (lf 3211553)) (node (lf 10994736881380318609451) (lf 1630279) (lf 811043) (lf 3490121))))) (node (node (node (node (node (lf 548883) (lf 3293515) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 1468216364308684866) (lf 59930162520101)) (node (node (lf 954848893111279762) (lf 3449251) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879686313) (lf 15906513101) (lf 16980484331)) (node (lf 12684894365) (lf 35738222026797) (lf 1827033) (lf 1153060608667254972)) (node (lf 55528894275619) (lf 11806208975238779502624) (lf 139103053766861) (lf 3457315))) (node (node (node (lf 147339658756124) (lf 3424597) (lf 147339658756124) (lf 147339658756124)) (lf 7315267629) (lf 128106595147973) (lf 129757741613220)) (node (node (lf 1261025489527668744) (lf 3539327) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 29140480991253) (lf 14027448523) (lf 1957999)) (node (lf 10805829787) (lf 95509714830349899919622172) (lf 1794139) (lf 3227907)) (node (lf 125906229502117) (lf 9445602264933595480224) (lf 6510338139) (lf 3178801))) (node (node (node (lf 3422724115) (lf 3514795) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 12175256455500821782594) (lf 15638241449)) (node (node (lf 10404224882845128286226) (lf 1638472) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 170428463464470) (lf 14027448521) (lf 16040927409)) (node (lf 53328528777241) (lf 139100905971869) (lf 122610245001371) (lf 3293453)) (node (lf 11678310562) (lf 1613893) (lf 1585320401457348688) (lf 3359035))) (node (node (node (lf 46732801155093) (lf 3441003) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 5167996997) (lf 130857723322538)) (node (lf 2214830107) (lf 94902964506261946789871642) (lf 46734814781461) (lf 811059)) (node (lf 2885984291) (lf 4228341807) (lf 53332555767885) (lf 3408153)) (node (lf 8560118005452542083208) (lf 125907840311491) (lf 8302034753247350751392) (lf 3391811)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 113263121064130) (lf 59930162274341)) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (lf 434227) (lf 8707854109071898132676) (lf 130307900350669)) (node (lf 14832607389) (lf 33539064504349) (lf 122060287819926) (lf 25636356158)) (node (lf 55528894341157) (lf 141300197744829) (lf 123709890928797) (lf 3309861))) (node (node (node (lf 13691617436) (lf 3359067) (lf 13691617436) (lf 13691617436)) (lf 90673421238059478307651620) (lf 128107668971721) (lf 1612349146718289990)) (node (node (lf 119307817394325) (lf 138549740404776) (lf 119307817394325) (lf 119307817394325)) (lf 1387137825643986964) (lf 14966972619) (lf 7449960527)) (node (lf 10671579287) (lf 139101174472891) (lf 51133398212635) (lf 3416479)) (node (lf 1026919682631049378) (lf 4765294659) (lf 6376087631) (lf 3375413))) (node (node (node (lf 3422773267) (lf 3457381) (lf 3422773267) (lf 3422773267)) (lf 3154468903) (lf 129206509478091) (lf 1925227)) (node (node (lf 120407194837147) (lf 128658162139236) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703145) (lf 15101206733) (lf 15906709681)) (node (lf 10625756950164884652056) (lf 9298023808194401632412) (lf 120960977551514) (lf 3244303)) (node (lf 10920688686960707141640) (lf 55530505150531) (lf 1585320401323032608) (lf 3506491))) (node (node (node (lf 10182981059645553156114) (lf 3244397) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 8781505959783715651750) (lf 6241787981) (lf 1941613)) (node (lf 2214830101) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 68726792364093)) (node (lf 3422871587) (lf 106115691405487) (lf 68725987057693) (lf 3522841)) (node (lf 58827026571307) (lf 125908377215173) (lf 9445746396616225063072) (lf 3342661)))) (node (node (node (node (lf 145140366901257) (lf 3342673) (lf 145140366901257) (lf 145140366901257)) (lf 1053944578930204834) (lf 44535120453641) (lf 13134568224772871192612)) (node (node (lf 10671562903) (lf 3506557) (lf 10671562903) (lf 10671562903)) (lf 483379) (lf 6376005711) (lf 16980484325)) (node (lf 4228128799) (lf 35738221977645) (lf 15101272265) (lf 17249050817)) (node (lf 99517145063587) (lf 106115691323553) (lf 139103053717661) (lf 3457321))) (node (node (node (lf 148439304618014) (lf 3277149) (lf 148439304618014) (lf 148439304618014)) (lf 15906218155) (lf 8560262138234951729288) (lf 1612349146315407398)) (node (node (lf 7969822190145161576596) (lf 138550545711156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 16040845519) (lf 16040943823)) (node (lf 14966579351) (lf 139100906021037) (lf 12765570287955625001034) (lf 3547567)) (node (lf 2751782947) (lf 5570617411) (lf 123710025195727) (lf 3506485))) (node (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 102815008776339) (lf 138554169589866) (lf 102815008776339) (lf 102815008776339)) (lf 105565532881064) (lf 5704933443) (lf 15638077617)) (node (lf 123705863938201) (lf 4362592315) (lf 53332555817037) (lf 3178773)) (node (lf 10920940892388331913224) (lf 55531042054213) (lf 141302345490649) (lf 3350935))) (node (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (lf 1369121227842879528) (lf 7315628109) (lf 68726792478797)) (node (lf 6241361941) (lf 105015911211163) (lf 119311307415701) (lf 1711436585126035516)) (node (lf 87650737709102135901454371) (lf 864796144299262110) (lf 105181121517887267174711324) (lf 3277083)) (node (lf 58827831861283) (lf 1026937276696404162) (lf 6778806307) (lf 3342663)))) (node (node (node (node (lf 13423018121) (lf 3277139) (lf 13423018121) (lf 13423018121)) (lf 4094009387) (lf 12101532530700077023300) (lf 130307497435301)) (node (node (lf 18143619768341) (lf 3408255) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 6375989319) (lf 16980484269)) (node (lf 6375596059) (lf 68723839311901) (lf 123709622493337) (lf 3162371)) (node (lf 125906229436579) (lf 141300197728417) (lf 9298167940976811278492) (lf 3244331))) (node (node (node (lf 13825851550) (lf 3375457) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 58829979623499) (lf 7047028777)) (node (node (lf 1269787) (lf 125357211287616) (lf 1269787) (lf 1269787)) (lf 101167217803412) (lf 53331750395977) (lf 16040960209)) (node (lf 35736342749209) (lf 139101174472885) (lf 12765570287405265141786) (lf 3178765)) (node (lf 385063) (lf 13356277955) (lf 14967070927) (lf 3424567))) (node (node (node (lf 46730922074131) (lf 3539303) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 1053955576194228418) (lf 13355938164155175485482)) (node (lf 837756402579759250) (lf 1531963) (lf 12470404363979179180050) (lf 1153052362329948336)) (node (lf 1008894837821505688) (lf 532543) (lf 68725718605909) (lf 3211543)) (node (lf 128105521225897) (lf 112713432342723) (lf 141302345474265) (lf 3506497))) (node (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 14832738507) (lf 13429720636300764741676)) (node (lf 10537361557) (lf 103366643761306) (lf 120960776315028) (lf 140754468831420)) (node (lf 93469629776035) (lf 35738356260913) (lf 123709890977949) (lf 3277089)) (node (lf 96218878664867) (lf 43435608825923) (lf 7181459523) (lf 3162443))))) (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 13490512067) (lf 59930430971973)) (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953460909) (lf 14832738501) (lf 15906726093)) (node (lf 14832378013) (lf 35738222026781) (lf 1777863) (lf 7449862207)) (node (lf 29140078370853) (lf 1441187619047604256) (lf 139103053766813) (lf 3522851))) (node (node (node (lf 1417373) (lf 3473749) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 1245208) (lf 88520954929301) (lf 88520954929301)) (lf 33538661720085) (lf 14966989007) (lf 909419)) (node (lf 10805829783) (lf 106115557187765) (lf 52233044189267) (lf 3260675)) (node (lf 810742502202319010) (lf 9445602264933327044768) (lf 53332690034719) (lf 3211569))) (node (node (node (lf 5570207763) (lf 3375461) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 10404368998033204142098) (lf 1736788) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 170427658059798) (lf 15101206735) (lf 16040730801)) (node (lf 53330676293661) (lf 7084401006900703232156) (lf 122060556427466) (lf 3326221)) (node (lf 1384489) (lf 46734143692867) (lf 1585320401457348640) (lf 3391803))) (node (node (node (lf 46732801187861) (lf 3457387) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 6241755211) (lf 1071986469458493610)) (node (lf 1946378261) (lf 11584834534455804051498) (lf 51132995510293) (lf 679987)) (node (lf 3422855203) (lf 4228341791) (lf 68725987057749) (lf 3424537)) (node (lf 8560118009301034123400) (lf 125908377182403) (lf 9445746397716005191840) (lf 3424579)))) (node (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 1646665) (lf 13134568226422340206660)) (node (node (lf 1252017190694215698) (lf 3416479) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 3959857203) (lf 1695823) (lf 130307900350637)) (node (lf 1302559) (lf 68723570860085) (lf 15101272277) (lf 210014103650366)) (node (lf 10773132750418941878306) (lf 106115691389105) (lf 139103322218701) (lf 3375401))) (node (node (node (lf 385055) (lf 3391835) (lf 385055) (lf 385055)) (lf 11879686315) (lf 8560262142083443769540) (lf 1612349146718289958)) (node (node (lf 119309428007061) (lf 102266661453876) (lf 119309428007061) (lf 119309428007061)) (lf 11363464594523139899412) (lf 16040714443) (lf 7449960495)) (node (lf 12819095707) (lf 103916399665325) (lf 52232909905995) (lf 3449251)) (node (lf 1026919682631073957) (lf 5033730115) (lf 6376087583) (lf 3391797))) (node (node (node (lf 5570256915) (lf 3506533) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 1867876) (lf 102814874558611) (lf 102814874558611)) (lf 106115288703129) (lf 15101206729) (lf 17248919761)) (node (lf 106113677910169) (lf 9298010295745849426076) (lf 122060489179290) (lf 3260687)) (node (lf 10920940892388331929636) (lf 55531042021443) (lf 123710025212113) (lf 3522875))) (node (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 7315529805) (lf 68726792478821)) (node (lf 4093911069) (lf 11584834533905444192282) (lf 12544200348022960848916) (lf 208915598770268)) (node (lf 6644097059) (lf 106115691405471) (lf 68725718556749) (lf 3162395)) (node (lf 58827831877675) (lf 125908377247941) (lf 827491) (lf 3162439)))) (node (node (node (node (lf 145140367032329) (lf 3162451) (lf 145140367032329) (lf 145140367032329)) (lf 1417261) (lf 44535120437257) (lf 130307766132933)) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (lf 417827) (lf 7449747535) (lf 15906676941)) (node (lf 6375612447) (lf 35738221977629) (lf 15101272217) (lf 141304224555201)) (node (lf 125905424130211) (lf 141300197744817) (lf 9298167940976811344076) (lf 3522857))) (node (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 7969822186296669536392) (lf 105565599039546) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 8781650092566125297862) (lf 16040943791)) (node (lf 14966841503) (lf 139100906021021) (lf 12765570287955625000986) (lf 3383707)) (node (lf 3154452519) (lf 5570650179) (lf 123710025195679) (lf 3522869))) (node (node (node (lf 84672462880915) (lf 3424615) (lf 84672462880915) (lf 84672462880915)) (lf 7449600047) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 120407194820755) (lf 2064508) (lf 120407194820755) (lf 120407194820755)) (lf 105565532881048) (lf 5704933395) (lf 1153052362330144976)) (node (lf 123708011454621) (lf 35738356244511) (lf 68725987057755) (lf 3195157)) (node (lf 97318121824421) (lf 55531042086981) (lf 123710025113761) (lf 3375425))) (node (node (node (lf 117108525670547) (lf 3359091) (lf 117108525670547) (lf 117108525670547)) (lf 1369129474381430828) (lf 100344827939109294114947140) (lf 68726792478765)) (node (lf 6241624093) (lf 104466222637226) (lf 121510330671253) (lf 141304224653533)) (node (lf 11208532131) (lf 105565935485086) (lf 123709890978005) (lf 3391773)) (node (lf 10994520702001000833058) (lf 1026937276964839618) (lf 876643) (lf 3408201)))) (node (node (node (node (lf 13423149193) (lf 3342675) (lf 13423149193) (lf 13423149193)) (lf 7315234859) (lf 12101532526851584983048) (lf 129757943210180)) (node (node (lf 13745439023113) (lf 3441023) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 7449731143) (lf 139104127590605)) (node (lf 4228112407) (lf 68723570810925) (lf 119311307448473) (lf 3187075)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 9298154428528259072156) (lf 3260715))) (node (node (node (lf 1204243) (lf 3408225) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 58829174300739) (lf 57731139051561)) (node (node (lf 50031738724379) (lf 128655746220096) (lf 50031738724379) (lf 50031738724379)) (lf 103366241058964) (lf 1513254010252525640) (lf 16040960177)) (node (lf 53328528793625) (lf 139101174472877) (lf 122610379350219) (lf 3195149)) (node (lf 96218610196643) (lf 13624713411) (lf 14967070879) (lf 3473719))) (node (node (node (lf 46732801122323) (lf 3228009) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 1053962173398212802) (lf 130307900137643)) (node (lf 981871590655615122) (lf 33539064422427) (lf 1744981) (lf 1153052362061512880)) (node (lf 1008911880453079196) (lf 4362592303) (lf 51133398294557) (lf 3227927)) (node (lf 6789194545579406164104) (lf 117111478853827) (lf 123709890961569) (lf 3522881))) (node (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 15906480331) (lf 13429788191944845393964)) (node (lf 12684861595) (lf 104466155389082) (lf 118761551593620) (lf 140754468700348)) (node (lf 1351717) (lf 35738221944865) (lf 121510733455565) (lf 3359011)) (node (lf 102816082665643) (lf 4899528771) (lf 7181459491) (lf 3195211))))) (node (node (node (node (node (lf 141841429446674) (lf 3457357) (lf 141841429446674) (lf 141841429446674)) (lf 102816082649251) (lf 13893181639) (lf 59930430971941)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 15906480325) (lf 15906726061)) (node (lf 12684861589) (lf 68723839311931) (lf 1777815) (lf 25636487262)) (node (lf 55528357437477) (lf 1441187618913386528) (lf 123709890928845) (lf 3178789))) (node (node (node (lf 1679517) (lf 3490133) (lf 1679517) (lf 1679517)) (lf 7315234853) (lf 128107132035269) (lf 7449944103)) (node (node (lf 101715094462613) (lf 125355600674856) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136125476) (lf 16040730831) (lf 7449960527)) (node (lf 12819112095) (lf 106115557187757) (lf 51133398278219) (lf 3326211)) (node (lf 1026915284316102818) (lf 9445602263833815416992) (lf 6510338127) (lf 3244337))) (node (node (node (lf 1812127763) (lf 3391845) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 12175328519692063703115) (lf 15638012073)) (node (node (lf 10404369013426501148690) (lf 1785946) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 170428463366166) (lf 123709085556937) (lf 17248919785)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 122060556427418) (lf 3162383)) (node (lf 26940786663461) (lf 55530236715075) (lf 12986944728738600452128) (lf 3440955))) (node (node (node (lf 10182836931263069331474) (lf 3539307) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452263) (lf 7315497035) (lf 129758144315562)) (node (lf 4093878299) (lf 11584834534455804051482) (lf 1531274456545771588) (lf 203416228479026)) (node (lf 6644080675) (lf 516143) (lf 53332555767837) (lf 3473689)) (node (lf 8560118009301034107016) (lf 117111747322053) (lf 9445746397716005126304) (lf 3178821)))) (node (node (node (node (lf 13020446866) (lf 3244369) (lf 13020446866) (lf 13020446866)) (lf 837765199746654370) (lf 57729259987013) (lf 13134568226422340206628)) (node (node (lf 87421443301523) (lf 3441021) (lf 87421443301523) (lf 87421443301523)) (lf 3557187619) (lf 5436465227) (lf 139104127639757)) (node (lf 2214846491) (lf 68723570860077) (lf 14564368585) (lf 210014103650366)) (node (lf 10773348923201055662114) (lf 106115691389089) (lf 139103322218653) (lf 3408169))) (node (node (node (lf 647199) (lf 3440987) (lf 647199) (lf 647199)) (lf 11611234469) (lf 7969930299079227113608) (lf 1612345847780524070)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136010772) (lf 14966972615) (lf 909391)) (node (lf 14966579355) (lf 103916399665309) (lf 52232909905947) (lf 3482023)) (node (lf 1368103) (lf 5570601027) (lf 12913153249393756454942) (lf 3424565))) (node (node (node (lf 10134659219) (lf 3539301) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 129206375243971) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 1008921229322191048) (lf 17248886993)) (node (lf 123708011454623) (lf 9298023808193998979228) (lf 1810525) (lf 3293455)) (node (lf 10920940888539839889416) (lf 46734412161093) (lf 141302345490653) (lf 3178813))) (node (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (lf 26941189365801) (lf 6241755205) (lf 59930565189709)) (node (lf 6241394717) (lf 105016045559963) (lf 1531274456545656852) (lf 208915598770236)) (node (lf 3422904355) (lf 105565935583406) (lf 68725718556701) (lf 3195163)) (node (lf 58827026554915) (lf 954875284611965122) (lf 7181475939) (lf 3211591)))) (node (node (node (node (lf 110512261243017) (lf 3195219) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 57729259970569) (lf 130307766132901)) (node (node (lf 86871620378770) (lf 3359103) (lf 86871620378770) (lf 86871620378770)) (lf 417811) (lf 5302214727) (lf 15906676909)) (node (lf 2080595991) (lf 68723839311925) (lf 14564270233) (lf 17248821441)) (node (lf 99517413499043) (lf 106115557171377) (lf 8265136760400524181660) (lf 3162411))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 8560262142083443753096) (lf 7047258185)) (node (node (lf 7969822190145161576584) (lf 128655343566906) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524836) (lf 1712209) (lf 131407344681134)) (node (lf 8191210140627843104918) (lf 106115557138605) (lf 12765570287955624935450) (lf 3211529)) (node (lf 335911) (lf 6644392003) (lf 15101321423) (lf 3359031))) (node (node (node (lf 1220629) (lf 3457383) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 129207314768067) (lf 13355938164705535475786)) (node (lf 120409073901723) (lf 101716906541208) (lf 6107586627) (lf 1153052362330144944)) (node (lf 123708011454617) (lf 4362592315) (lf 53332555816989) (lf 3227925)) (node (lf 128104984289445) (lf 11953868503918762827842) (lf 141302345490593) (lf 3408193))) (node (node (node (lf 117110136283283) (lf 3391859) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783085) (lf 14027432139) (lf 68726792429645)) (node (lf 85837127663781805736280084) (lf 104466222637210) (lf 120960776315076) (lf 141304224522429)) (node (lf 11476967587) (lf 105015844126878) (lf 123709890977997) (lf 3178785)) (node (lf 10994736874783114616866) (lf 1026937276964864197) (lf 811075) (lf 3457353)))) (node (node (node (node (lf 368669) (lf 3375445) (lf 368669) (lf 368669)) (lf 3288703013) (lf 12101532530700077023240) (lf 129757943210148)) (node (node (lf 1261021641035644936) (lf 3473791) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 33538661834789) (lf 7449862223) (lf 139104127590573)) (node (lf 6375596055) (lf 68723570810909) (lf 123709622395033) (lf 3195139)) (node (lf 125905692598437) (lf 9445602264933595545776) (lf 9298167940976408625308) (lf 3309867))) (node (node (node (lf 1543675923) (lf 3440993) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 58829979639883) (lf 1621353596925313064)) (node (node (lf 50031738740763) (lf 1572928) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163456660) (lf 1513262256791076940) (lf 17248936169)) (node (lf 53330676293663) (lf 139101174472861) (lf 122610379350171) (lf 3244301)) (node (lf 11275657378) (lf 13624729795) (lf 1008928926708908190) (lf 3506487))) (node (node (node (lf 29139004497941) (lf 3359083) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 1679437) (lf 131407411765419)) (node (lf 981886983818403986) (lf 34638576115755) (lf 51132995625029) (lf 1153051262549885104)) (node (lf 1335331) (lf 4362592287) (lf 68725718605901) (lf 3277079)) (node (lf 8560118009301034123428) (lf 125907571876035) (lf 123709890896033) (lf 3547567))) (node (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 12953460911) (lf 14027432133) (lf 13429788191944442740780)) (node (lf 14832345243) (lf 1548349) (lf 120960574849172) (lf 1153060608667254972)) (node (lf 29139809902627) (lf 1441187619047702576) (lf 139103053766869) (lf 3391779)) (node (lf 129204361732267) (lf 5302198343) (lf 1876069) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p2446606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e40ad4a7388a60f02538c717099a1b72537c89d0e0d29b61f4861c94d70bf417a80fd11d9260634b89808fdb22143f64855910621543164a6985260d84173447d8a8e151411e837181fa11f4015436f86e200d41b74a3d911e20fc2b58a3d0de1299e318892392462152532c2630421298e2c98591005529862c6858f0055297e01380290689297615d82b7020e020a4e4c5ed1391296e14983530581296643b86e694af06dc480c5f5120106560ca861e94ab18dc3964a5387a62912528c23706891cb61e9872d0c1a23dc43d4a4f8312293c50b4747910a1d1a527c92d054d29361de845a949718ac4cd860c9493041c4ba4a47851a0a9a522c4e710961842521c8ff0581290633686ec9047220c4114849910621223b2c8830ec928e651c889e947f0d841614a158bda18e450a4a3d81da171251dc5f50d4a27d23e0c7df0f8128e642b862a946f2824383497b8d461c22498c64112f5209e4138931055128d61ab87089467190436f4a318bde183a3a5c74b006528be35186da92d725ac2e24a2d8b9621064218840920f241c32c4a2b861a1bc2514c99f0de1289e3768a25933e1c1a511c5c50de22886445883c943f0a2c15349ff87f227fa50cc0571431287603b82bc94370b4c03e82d894330f0c27e4a178312244a50ac1890c21284e335860c9423051c2e24a0f80c60aaa506c28b0e5706dc373862d0e5621da505c89d0f77220c3dd4a09913a281e441885493bb228439884e690eb27741608877111a1ee239ac73510ea1b9a502c2ff0de1280e14582a894031a8c36c49ff8d4618aa4fec57f0a8927ee17f870092870d5c4a147dd91460e04399c7330fb927e6352862a93ef25c437949f5836e18b246cc8d9109127ce352862c93e30f4430649ef8e221be24f6c5650dd927ae388870293d31c4c38149e78cda1bba4f2c089013d278e2b389e189a6135447249df8bde19bc1ea860c93bb0a4c37349db8582248c3dd471f910e1c7a4ecc1450e7b1cf401949d785160b0a4eac65b0cb2119c22149d38d4a268a39dc73b004527462d0870e926f018c274471d926e183238dc71d0e35273e17f83a2939b0c5c37849cb80c60aa24e4c3d30c1a212c27349c783da07cc29a8533138b02f406089c3888210ec47247fb910a1fea1a4c3bd08f20fd21a3c349004a0d1a4a5c713138224e434c894a93831bf437d859312e926fe378889791121cd444b88e092ef132c4bb4939867e24e24ddc9bb137b163434e86f89377253437c86fb0b1e24e24dcc47d08b11a86244802b0b1e1a824dbc48507dd26ce24283f4935f26bc34e869f136526d64d7869b0d3226ce42f802b13630cfc37e49af8df21bec19e885e91df00440514125824a04c41d1485f8b0a23ba296c6f311121cd442f88750cae14b437349ad85a2055c05b49ab8a3e17a24d4c5b70bc1259e082848912cd269e0de81e28fef21cc3fb450187d614024d2c2390055268e1ad870893431bb44cfc92b111126761ad870a9337214442249998342265e321861e932b1a6c4c9c3410df526460d08643131f1a0430f4495892612524c6c2cb129124fe165893e93170c9415b475185960a1c1ce472980661ca43a84989861a0b9a410c821111a20f24c3c3bb08152616357870693070cc438049818d2a00aa3cac7330f291e46441879092ff24ac422497d92e61bc24bdc3eb0c3925e634c86de92ef1a5436f49758d32259a4b9c8d90f5d25c646c882292df17b4317496d8e0e25ae495883a92d3099401d47cf8f5a1f5a24ac4950e0d0c8e3e783228f5b22343d64847911a211a4b3c69b00552596348878c8ed3210c3b4492392461c224b1c6a50c6525861f384f68edb22143b6495f826a0dd24aec70b093e1c223a4c033018a1d243b7c8870edd256e19882f692b30ad4311495787da00aa4aac3070de11e4e3d881cf0e5f1cbc3c949538dce1eac44c887492a316ec22a854c929f0f8427b494d8d3e00aa4a5c5910df1252614383a491172234445494792561eaa4a2c6910f551cae39588529287168c385494186621bea49fc287074d24f622b854c927715d42a347b58e661ed249cc33d00551cc63988826926f13ac425c84b10e6209249ac2ab1267209c498c8430f6524be4468820925b23dc3d8492b9132225a494c3ff0c55249e17287c38e6a1f0a3fcc7310ff1249634486fa9247220c44e47f191021fc2490c5f50dcd247e19d86fa923b1dcc3cec8710f39246e146830d054d24663d588519132214248bc485005524561e98610922717b4307472d89a21b9a23ec47b08f9026e1458897113a1cd439687ab0faa1eec154838101360b0a3f3c7fb110a1f9a488c6210c3e121c34b802a921f188430f848707dd24361068668921717bc3368656921317bc33688df0cae241e44489059132217a481c5ef0cb511f623e86f892030b0431688ff8f7a215e439885691fb06e40dd88dd91ba001a47dc05709d123e606c854691ef1cbc42548f587a6139a479c1b7058123c624486608f6f001c0c587b691df160c01548ed8cc619a411e88eb88fa00aa39ec7490e43008c390873c8e371c6c00348e988ae199a473c06511cb001c3dbc0230e36221439d469191321eda347c6910d1e00aa471c32505ed23861b0870891bf0c5c37748dd80661c7c443874891b71d2401948d98e5a223a46bc3bd0cc1) (ReplayFast.packedGroup 6 0x1f3e18087ce969703141734b49936a22fa59fc9b5167d18f61e9863d09ce1b8448a4b478492094c0e646ff8dfe151c17f80bb05cd2d163a388db0e7624d41ea84ee967f2cfc45f43c989a60f242734b3f8a4622a459f85a90b4e0d5c59c8709051a0c043e78b43851a2d0c3d586910f860b0c566804705cd2d0e1468b2d055201745668b430f712b361618a9d159a02325a1c7c505ce1d241724b4189ce0f0c3114b3f8a462ce459ec70b06ae22fa59dc4950b852ce645f889d0f5e24b4596828d11461ccc44d87c506ae0c04597837f05ce0b9452382a904e2058c02e80c50ee21dcc391879d166607da59bc05d09d52476062891d03ed2cd61e984ee9667134c2fd87e28f9f018c56087cf05512cc61018662965f0c0409f8380965b0a341858b2b80ca0aa258ecae3163a2352594c12907452c9e15480e505cd2c9600881d096471964233865a96431a343114b1f8022108258ecb1d11892c6e146835706022c6a58ec2db136a15fc37e86f9047a0d1423e80fd020e152c27f84ab0d06293256fc8a30e66226c3e2889d0f5e0a341ab830115bd1d26127874896370aa4173837f15820e0402080e304e201a43ab874a88fb1bf423e86f896331a3c37d4b178956293258ac80b09792c4e2fb85f911b92bc63e688a2928b1a0c37c426f8aa21344146826f126e05fc0c2881f125e1f7c39a883d0a6a14cc2e180bd01820edc23088e4926b159c2b18720925b0a3457844e385561b842718610905705fc0c289e08ef325144154309925a0aaa137c063126a24da115c3b71136202445189c70bfa10ec21f86510e3e1c6c39d88db06120614137822a888b0edc56185ef0be61c7c0038779100a05242e38461091e1112588c4d309aa1c6a587c56315e92c3631e891491eb13442a888f4961713643914b098cfa008c4374b0783ee1e743ac4b058312286642387ad0c2228641554b0380ae13f2571c8c915c62c062d188c695ff17ec57ec4d710292bee0da81b311b92be628884f695ef154c57a4ae395c622a257ac4bb0b852bce0be862495e30c24577c185054d26e634489b914c61be2576c4d909ae02fc46e49b98d3e1bec11c82310c46198c33383e5095a26e2575c7fb0e752ba61b08a5895cf018c2a884e895cb1ccc4514ae390e20d840db8a0b14b12b861b088f295bf0aa41738ac10702038c020810f018a01a456ec7570ee12b6e2fa86a5102a226c3834ad986ca0d8c39e4ad78182239256ac7570e7d2b4e56785930b221a3c49c86fa95a30a3440a4acf8df21bf419f868e959b1d743a54acb90e22b2640a889a958f0524393877a958b226c43847778eee0522561c357105629ae4a3870a90570c044154a5985260b02527c1ff0cc927ce4648555118d12be25284af086926ee1a9830706fd22661068a6a884b109421486d8911b01fc19c82b8910f260401583ed0c452216131826702f5220e1068aa70cc52206553866090ff17d44f9487990e221e243ec12f01b521ee2f6866d0c1921e64ce88b490e717bc306487186c21c2a42ec6bf0d8e1982421c4fd021213da41bc22d0cc520760bb881c9063062448d482d85760ae411c81a690570a340c482a68cd319841198668903b08bc0d2481b830e244a40cc639149d1f4e38a89ba80471f4c01140078fa6001a019c8370065204641b8810900720dc401474190e21d02393c8710e4d1c964388724900321c4400478191021e02391c8810e45205e440885c8f1322043c4475d91021d723abc8810ead1ce644087388f43221c3d047fd910e1ff23ccc8870f311d5644387548f0b22143c24797910a1e5a3f1c8830fc51dfe441877e8e9f220c3a74815911a29621dcc88d07711dd6446877481ef223407b4809911a20b23e2c88d0f891df644c877c8e8b22643a247df913220aa115c7df04551d363ef874c8f9b1f7c3e6476b8fbe1daa250c8430941201e421883088eb21cc23a417390e605ca373c87f0dcd1f9643e86e68fc721e437347e190f61b9a26dc81b09b51e8640b84da8f0b205426d4783903a136a3c0c81909b5128640484a088eb201c23a43b98fc60ee23bfc7e507711df63f083b884571e8411541738f0605ca3bac77f02e51d3e3c081728e9b1e140b947458efa05ca07bc77501ed00ce3a780328e831d3401940238e8a008a39fc73f00451c9e3a08022800f1c9c00347258e4a001a391c723000d292e2f68a4a939318dc4e449b58e2626d24b1c5f512c5285e31c8a16950f08bc5434a77859629da526c47914992b060a38380957f042c2cf8029069d2af600b80b6957711542a2492188aa199a43bc88d10ee248255cc5b70bd12ade34186fa956b05441d34ab38dae129c36f4ab188aa12d2432c87310c92abe1b38708955b005c05c4aab854e1ebe44187ae90c322344304aa9825e0bda4b3c6fb12ce1bf2553c6850d0e00aa3a3c74700652a962258660954712143114aa18ad62a7e18f86f0953b095412982c095370da454cc5a90e152a5e02f831f05512a561b3873c952703cc1544743804620dc3a146dd8dc21832241c6d709061b72548c15507451c7e38f80068fd322043f44a8f848e09141604a8d85fe2a2e02b82a895130cac37d4a8782ee06aa542c17905e92a0e2aa86ec950308bc17a4a7f837217e43164a7d8d4a1c1a53dc20d05e929e61ef861c94ef06844c54a758246)) (q (ReplayFast.packedGroup 6 0x18b4335826d096e28ba2f8c5f10be61c6a413c82709dd300e01b840a98031a0c3304821904217125ffc3d5079a23925fec73511112fee255854a97f3143427d4a31831628c2345c68d0d1600aa5fbc07d05712fd61a083430055245e37d86f906820d0c48b49a58df61be430f810b13492fc6199833517e12fce1a98beb05852fc6531802b090e1be2573c4d115cd2fbe068854a97db223c3774beb902a1ee25f4c0ff05f52f9e17b823105f92f96125816903e92f8e0d0861e97c30c5c0c48bdf90921ebc3078bdd8dc60a9a5edc46307ad25364a6860c97b317cc14787e28f6f060c3db4bd7863a19e43774bd58be60a3c40a4bd38e422f125e8c6910e6a0b0c16085f701122f3e04588fc979b0c342ad8bcb855224cc2744bc9859a262a5e3c12b012d2f1624d812111b52f0e27d84fd0216255a5e0c01708652efe1f38a96977b16ac4c249a9898a26a25ddc6930df12ee626585ea976f0a141d14bb589a214d25d9c2850db52ec638886fc975f058c10c81f682cf059c0c74bad8bee1f8a5d5c8890fbe14ca5d4c7cd11292e9e2758ba58e621f925d1c1570bc92e8621183bb07e12e7e2c786fc959f2b3c2c78b9e929b23dc3f048ef80c623ba34ec69d12992e7e5678b19173b0cf4530424583a6073c12282749737008c4094b55851a0c2c5aa4b998ad62e5e18886f084a7092412981d0972b0c3c3774b9383a2073c10f8274972319d437749fb8a9e27ea5c7c29b05cd2e360a38384971707244584b79836e29625bbc5f9036618b25aec4f716a30ef423c83f096730d5c5604a219442171a58dc7390e7d2c1e0a3806895472a8c311861f0d7e190446b83ee960313442734adf828a03cc2e24a978a1e13da51cc51109f51dee2bf84fa82971dec0a549f38f5e0aa24b9c88b0f7124b64b98a2a924f25cc15448318d5e0ffc51c89848f9f0fac27e47778fbe20ea230c3570e1509be5bc854483932a5c0e486e904de1c62222c6810c3909be464830d051a09bc1b08b51118909be46488a906f20c34146826f118e27cc2d18b5d14560d941b1888f1112224c3d787df1256210448d82a9125a05fc230877684df0d8449384dd06c220c20e4c1c9119108ae311881d0ccd07260e487cf118a235445488a11082226c404889d0f5e208c1468b2d15be2c0446384d10aa209bc40a85330a6a10e406080bf0456111446888cd0d12199c40e8b4095bf1f3c0e48a97118a22a446a85230e262ce20e4c7cf152e2b7c45488d5118e2ddc46a84dd11461ccc44d87c5113a281c3d7828d125a1c4c45f835706022cbc58d82e705ca0dfc52382a9006202f4060817f0392071c034887f160d2dfe2ab8b7e971323442f788cc96ef228c3998a9716ee2e1e1ab8b8586022b0256fc8d50a4613743e78a9715be2dda3e7c7cf11912dfe05e85348f9f1f3c4384b79825e152a0a4c1490ef71d043bd446b8b9211ac2e2408181f6014404047cf8f9e0a3454b82db0b42168c45488d5118e15fc2a380bb16fe2de45bb828d06022e0e56082e717031f143eb4b798b46231c2d088a50a222de43d5869111e52dfe1ab8b7696f315fc27b84fb0a8e151402b80fb00a2036c1de8479055200dc17f845b0d1e1c02549c28d15251f3e3e788c88e930a3415482e705ca017408d87488f9f2a5c3e78b0116f12df6344870095270c2c5494b4388e61c823e7ca9710e22d0c46288d506c21f3a5a1c8c50b4e16a429188d506c223845a1830116ed1f3e5bb828d0f9d2de6385835716f12dee0f4866296f323545bbc713117d2dd618786ef043a0b925b9c6af14fd2dc61b2836311b52dbe33c881a947f0a4c51f4b6d86ae2c9a54bca9711612dae385836306ca1bc437685c316760c3c236873c96d311dc2674b27860e2b02571c36116b92a5e4648b2715c60d845ae88c68eef2cec2e2874701d61dda230ca9700b2168c59d85c311b61c8438f846109ae14ca5aec5550b4628ac4cf870a96af045c02380c4964f2c9c46445718ae220ce3938832964f2d5c5718361115220c4493c28d061a2c9a418c523051a0c34418888f11121ebc3e1892b05520b9c38580410b5203143b8875716d201a2418c523051a0c3451586ef0ad2249c418870b113a226c45087650f5e1f1442082a905ce1c84393804116ba20343ac802f022e043c03485c90142004425e4b279542223c44487af0f862c9a54bcaa112e62a5a5b4c5a70b520a341868831111e22243d787c312560aa417382e50e1201643a448318b4e16a4146830d14561bbc2b489270e421d0c46d886d10621c2444e889b0f5e1f145ae82e690630a3418686ad049e0b9433d87c70f5e20c2493c28d124d2b5656a806895eb15a457a4b67897217225b2c3eb0c492d8e1f584f696c305fc4724b5f87ca13da5aec28d125a0aa4393804116b71dcc0624b598002001426d4b5795c60d845ab88c8924f24b410e89270f552d5e146830d16a3159451588890f8624ac17287090e16093c5a84b5580ca0ab25a8c5a916a222a25a9c4d500ba13a25a8c5651456223c41188931082222449587af051a0c345238b2d125a0aa40bf805d07922cee2d38b3a87931d1c1e488da95c72b8c4584b4f85361c6a5a6c6fd0df61a7c42f43c98e760f2438f4b3f8be617c438f4ae395c6232241cc729107216ba571cae311a92c7626984d50e3d2b8e58e8b3f15c5) (ReplayFast.packedGroup 6 0x21fa6b4c58b154d2dee5bd82e49acf064c15b4d658dfa1be46b1c69917e93586104803a9abf1b3c2f24d5d86520c9c0154d5b8e020cd619a8d59866600aa6abc6fd0df20cd434e4d5588761cf250dc2b714360af2636c71118d9241e2f789e70cda241a653c229194d087e112821e9aa7226c3e28a689aa30374015812d0666080417a4d4f8d66353635a803a9a9723242a888c69a9308a41904d4789a6135447e4d458d0619926a1c5810afa00aa64fc5ef193d06ae11c81aa98f708ec15e4be383422f8c310848718f5350611c810b069534fe5b68c37195d34f603c82cd05712aa62e18adf17351a3e2b28a4086f71a3c3314323826a2aa2110c1b70c7217b40c48611108a213c42886910f2a1ed4662862f05820b145a381cd054e0aac24e811d04420dec0788747064534ee27d84ff0a320fc269cc5870b1600aa69bca09198934d6333866104c6083a3aac7550eb5319e63386f89a671a4c53689a49a630fac5b1861d0c42210c697c489047600aa696c1b70c7618ba695c00d08a60842694c451005615ec095c0cb0a8d014e09580529a4f179436685e29a4b034417d4cf38c8e33ca691c1570bd134865f28d1f8f2e1cea68ec6470dbd346e0d78cc49a330a141d34d17812a003a68ac13100a92da62518b689a27226c47042c986c20a4c1644d118dda267c4ce45d58baa055455386da8097012c0614d0f83d21962686ca35133e32ba525c3d31495342e1b08d09902a226c3874a25944a29020b7c16f03ed341e6578d05933e1182681c6a51981292e31b8a4a9a030a4c4564cff97fa1bb267ec0250b3d014e02980da99f7134c0c188e699f30d242a6854501fe12142cf4821828e208449b4cf7886610d423f83f499eb005c0f34cf3802e079264ac26700752f6e31b8bda992718dc64a41c9853a0722518c6711461166607d802a8b2b1654013859897b717b46494aa38d022a8a3e8c28d0fa127e62fa89f896df18e45b744a9875a2f6a1dfc4a9077d31260bb8c48978f014c5e34cf18ed620a2677c97d143d33b619586fc93b304fc4ec4ceb86763052674c5a30aaa170a3c9c0110f26283a60cc30d1831339e2d3898499cb01f416782ba99c70c343774ce185960ada66fc35b18b132562f68c9499bb05dc0d34cdb841a198a66cc07d05792f8618b8be117d91b7649788470db9335e1c08387048e09ca36ec6dd09cd335614582c499a70c6437749e9865627a2668c6b1199f1c241288cc492cb0b144b281ce999b28a43844ccb844608a41c34cc988e611b42e54cc7844209ca5b3c5a716cd33162f6862c998719b42f789e70c1e0bfc0be82b699830d6c2f68639036e248c3164855836e215265fc5a313390efe1df840a997b0d443844cbb863632e62b786f0996f15b41e784e68c0314cc37684390cd619821ecc60107b132d60cd82bc99671ac43844cb182fa073a657c3070ddd32b604182bc9957115c2a24a5d8576013c52e4ca9827a1712653c22306fd329628684f693df1a0c4f74ca382760e02650c0d905f5327e336860e993b19dc3764b9b973612f264dc55b0dd9326661b8380992f03642a54c958aca324e1e9860d192323dc44886ec991f01f427d4c8d8c221b8c1554c8b850e1b5a644c33105e9321e08489b7190b002c0414b8197020b92641c20d0ccd31ee15d82b7020e31ea640c2b718ff0cb4197802a98fb0aec15b861f0c42041c2438c7b847a00aa63cc20b05ea09a43314c7785ee0bf40858231005531d65da8c73900e2282638c5bd01aa151a637c489021600aa585c4d7161531b6634858f14c225d4635c3330df531a637e86f9066a25d2633c68f06861bf230dc4ff0c360af25eec8490f5e2f743084c65899a14642f049f18cee27c257acaf50b86171425c80ed0e79318e38982870dbd31863e6886698bf1c244ae81150492236a62ec4cd0e2e17aa62dc02310de19ea5fdcbfb0a8d316614582c098af05142b385c498ab10a44db471d87a61c72629c48707e1314628e80b0989f11e422c4c4d81fa036a625c58913dd3126117820e988f04140ad47b787aa0f343db4a8d8e022a3427f481b9226206c6234b47836a2d1c3164acf8e2a2b3a0c3c187188f06044724b1f83060a3c155492d925a246a248c011163e124420e4c3d802230f2622c28d1031310e2d6870a98830c7c02f82ae987f1a943844c3d87fa107261dc35f0e7930e62a284b30cc1045608981150e1530de44587d682d705ac0b082a6986b0a5c26a88148923124425f44938b96124c25e4c33807e2392618c3c511c930be19882bc985b0f342734c2b8ab61bc2614c4d10ab613a2577c31315dd309e18982a7043f087c1bf4c258a2213f2611c49b0c5530861348374838f0c5c1ad828b113a228c3d787bb0e660a9c16081c716c30c5c1bf4185830a2d82595c3151655307e3d18272983b0f343914c1b8e16257441c4c19924e1bba60bc6ab0e8d305638986fa823f0da4161811f0e15304e1b4808b058530462d1870b0a6a0d4405d82f687130aec1c482bc981f0eb42214bcd940a0bda3e8c4d117990c8639387d106412f360318bcc981b0cac17a4c0b864a0bd2597c355165d30261b28a98980f060c58e4c058416198a517c35b0581180644586ed125e205430084e68be72c443c3818c884317b40db8a590f721ef4423872f0fee215c30681d10842))) (q (q (ReplayFast.packedGroup 6 0x42409a85bb007609a46f98619057e36f41b749af8af600aa1cac85f06de0ddc4d78939072a098411f4db5835a0e240058db49c43222449587089c37042408582bc9b9300dc6e44389835a386c27a83730aea18643218dd907120dba70dc373035a37e632089b69243080c490803a915f0c3418388ae96f31eec45c8b7911510dce1b981ad1bf204d429e8e0506ed37e61b981ad090a2e846fc84290a1604c470d4df9890a0fdc5a8858109e2373a6f0cb4305710dce6f085a1035a0dcc2bf8351078637e26c1c2691b0537860d68373090a2e842c084f11b9e142c52681311b91373e28580530a9936d61de8dce871700dc0968a4d0a990dce0d6848507860d246ee89b300160e2c6f0854d026a217c6da803b06e612cc70cc2851bd936d642f86350b422e2412d826106a20dbc49c823f02fa36d43854de18786378470bc5a106a237e26f0c1ad069226cc0058dcf8a9a0e2e07f812d01b506b60d6838b1c2e373c30c8dd71c320f946f08e211c1e003a710c6290a8e081417786630d8608fa70cc38b1b9e375c70b81ad1c3204d47078e2107be003a710ce19026a0e2c6eb8e0d1c4138666e78e190a89384663f82bc9b9f373c6f08e171c4a3844707838b035a389c1ee800e9c4f2d442a582f30ccd389670b838b035a388e6558e1d91f2003a6e7ce17071606b41a48dcf192e151470e8e218cc2387e259803a9c3b09a446b800e9c37375c1bb4abb957600ea703ce0d1c0e0fba70cc6411c19385e7088de106ed38562a2854716a2372c6e34e119bae0e2a703c0291a69381613486609bcb282461f438b835a0e2c30c8de51c0e38147088e131c1e379c00783e30a960bcc17780d100560a1411f4e1391f2379c2a24e119c0a0dd2703c03904c2096c5268c970a96003c17780d107c6381a707c03b0956325a50ecb43143922ae4698a3b115537967028377007229341b7838b0c3215142a58dcb07123792706c479077a0fba705cb430579382645c88b1051a0b9a703c23f0055381601b8a4d1b9d380e146830105cd2b262fa8ac9187d37ee46288b911a22294458828d061a30fc4a389ca871706b46f0838b1b4603646f385451bf638061b58dff8b7600ea6fdc38b035a368c06c8de70a8a0bbc3808de106ea308401c825b1bf537f6352870e9b9b373444e4dfb8b6237da6f3c3bd001d0e2e6f387010df20e2c1b74df98c6a36fa2e9c17d1b7517462e885d30db515262a484609bef37cc6d74df5859e0ae26f9c42708fe133a6f8c1a9047d37be44d870a9ba71eec4eb4dbf9ba636fa6f6c7130db537a662687009b9701446e54ddd884e11fc1fb4db788fe1b6a0d6cdb71bc200ec0d68ddd1bae37a26eec6191bb937ae0cb823e9bd306b46d182ef0e02379e1a883c30c6a25fa0d6cdb71bc200ec0d6861912d200ec130817a9bcb16c46f1c6431bb1378609a8ddf825a151a6e6c8490c2115265728b6c835b375c01a81ad001a00246d180db1b96009c6e383f0835b36dc0068dcd035a18646ee803b01ae04d42a48a4d08a219041f74ddd84ca232e103817a835b37346db800d07860fd41a483f30052151409a803b040e25a4465898302f6191c0d648cb8c6a0d44641897e914f229c4658ddb987e37465048a3a9b9b37443208dcc9bb32e2c45c4dd784d2098433149898f8a26226e6c00d07ea0d246e780271b99375638b86da9ba72114495870a9ba300341f7802708f237346e7c135025a15226e6c00901b6152a6e5c0fb01b536de01b8db71b9300e41bb4dc7885213ea6e2c28d1311370e2fa862c9b6f00e45fd82f31b6e18643218bd09b8300e401b83749b6f16ec6db4dbf91a2233443d88d49b7b0e441c686da97ef0b345fb4db797f60bcc00686350a8a112422a83f10c8e0f0c6db497f91a2233446a8c3f12fe21ea6dbcb8900720d440e0817b02fa36da6ddcb891b6f36dc6dcc6a511a136de3848db5913a212430888cc9b6700e45e84db1851236be38c86da919f06dc51b48b3919e22ac4598221851608825e8c1c102f52c4e5e8873506ce2c4a6d6c0d10a8e36ae2de803a9b5300ac22888809b4f198c3428aa71b4b31fc692434d804e00a41a64d238e2e348a5cfc2cb057d1f4e38a8b9f0fa51aa60da86a90c592ee638b8bb899f724545a984ef19f6139a6d1cbfb149a152a6d0c57f169a1be4344869d01fa041c5fd854b149a13fa6cfc6db0daa095c1168643051136761ed843108ee0f026b7c02b168635ba6cdc0d70a8d366618886f2935713344d54d9785361cd26cac511191d364e2888d8f00fa13ec2428a6317ea36460ce82be9b1f01f46124ad7817a2b5a6c6c30d19c6362e5d482e69b1309ec0ee4d8788ae19826c2c3170701360e12d86da9ac71be46b18bb09b031e2439f4d7f88ae34d26becd0f05e935ee01583ed09ed35e64458a829aef146c69c84fa9aeb101c2854d298b6a34a26b9c6b504fa1b626b8c96d0b8d305e3568c169adf01e415c4d6d8662260c15c807912e9317e2ad853898671b44363823e96870ce419b802a8c53151c2a280d108a200aa111c35b0c5217dc61940ef862e1f64447889d16c20e0446f89cd0446317c0778b429ad71bec37c859117e930ce18b828b0e12227444d88a30f5e1eec445873305820b0c4e688df184e0aa40b580f308e630ca187c2ed05d20a6414d8311061e239251bc6a5146e) (ReplayFast.packedGroup 6 0x21ec46c89e684b300ec465888504b21b6a71ec8bf06b625fa465c8cb007532b630c808f035a379c64b89830c82190c1f78027005211fc6568e3f1c8615142dd8e3d0d6e22140074e3d8e32367c6d886db1c7a003a721cc971c83320c0074e3f811e06b46f38a4e995b0c945e48cac9c7b09640bd4de788f20d2463f861905ea0bdc70880d90b3208046f349a3838e268a533c1b706b6299a6fcc0371b9525ce46c860c841f25cc4aa408f811e083c71e857f1bf138f610784850a9e023c30c86410c8626dc27a8575117222a446a8b8b1c1622fc71dc955111e38e63dd88ae9a0b34144aa48b592aa267c51a48af836e296a456c6f1115e22b44e688b49ba3234435288b90c6a190c4da88a9117e374451a4e37940e28ea107c08f0c86083c71ac6351172234445486a51c5f28ec713ca0911c122de35288b69c0f2384094870899c32d0c6704d0185fe015c15e420f811e186470383ed1872389c6a68663026634042a38c391a9a198c281820e9c4f023c70383ed0c8618647138e331c5d389e01a81c104de197c7138e2f8b7a151a713c0d502f6003a680cb791a02221a70fc5b50a8e38cc09186bf0d82179a703c08f0c82383470386610cce1acc1378d609873115461c4df783fe09de13b823e9be311542d9854485ab006c16a81dc9bd70bac173824d03ed0b4e16980ae96f3033c0074a75873e0e8c1688a74967b36040c64a4f8b621512027c04f001d20b616c882c92430b2c15d477b8cc2098c33345cf832205ea1c5c1ff0cc50dce0ce82b6825f12b4526408f825e023c1c583731806191c23c83f3117a152c13787011296168405d82ff1a9e19940f488b906c22cf457882e886e704bc3248429011e0e2c4a289b50e021afc70f83e70ef62fd4083834504620dea094c35b116904965bc889c811f04bc0d6808f124212142e789b309ea350c1b98ba118060a146ec8b43149e37ac35f83a3024a04a42854deb9c662cc404ac00f012a0152527c485168626cc6a1828506e604bc0d68a4f0d7e0e8c1cf82cd188d293e24289b31a8613d4527845517a334043314a4f949e19946248e0a9243023c097892104de11441a48b51180610a45e886c30cbe37c46ec8deb09f537c60a78c5c9bd701fc03b8b43005637ac0074bd1825e24841378b510852114460183491c66151c27d85b51bb201fc03b8e2e924304bc6f88c030c8e009c0148479117a152c43e80091a69174657882e487e30c34175420f89f60fd422a892102673584331408f825e083c24289b309ea350c1b983f11806109c2e880351bee04cc2a0865f1bb22f440078055105a023c16c4bd1832e2f42099ce27001e03542a6813300a9389e10186669bef1c6441b86da8ba31c646a786db045a09e433284550075083e0978e271806191c013802908f20fcc45e854b07ea09bc43e80091a9e199410784fb007209f42e88df685df09bc22880351c66151c09985b500aa0bbc6d84e3381960354717c2ef0055389e3248423085237c4137834909f616f42a380fb00a6142a6f8c12f1a9e04bc32484291c3e0f9c27d83f508aa37c270fc3490cc137c63318d6112432484680c1ff00752486015807580ea003a1fac5451c2a152a177cb31001d096e1458d00825f24841c582ef1be210a46d183f500520d242a5802710fa00241098647035a06fc09785bb00761be435f825a9b47368c3bd8e15825e372a6f8c92107160bbc2d08b5107e6152c380894b01760bfc43c889b0f8a29a445c4ddb8b420f0c6dfc63511720d846df4921878618d42e942ef8a8a0bbc1a448bd96a20fc42428544916f22dc1ab88bc8ba722e41b0897e871715fc4d9438984fe1b6a1b9c57513650bbe2a28e15006e293212dc6d104d506b649083731bb60e2c2e98619035a0bbc42f833304b626d41ba425b84c2096c11f42ef8ba618641b989211bb60e2c1dd83bd035a12146f8857b00560e242a682f305de08fc3698e269be3174c0d6848506e624841de8ddb07160f942cf80d10a9a38046f84ddb877a199c6eb88d705e6153409a8e1e8ba724841de8373035a376c6a18e311242376c1ee81ad1a860ef41b983c30c6a0e2c32482831c5e350c193836b06a237fc2a682f30ba608fa717c1ad1bb615d42bf838b1be31c646f883749bb724841de8373035a376c42f8e2f1c6308143334e2f9bb606b42428e2b87ee191c714c9b51c2f233446888a91a0622fa6edc37312420ef41e186351bb6153417988e91c2d266e4cd8a3a9c4f30cc11f8d830d8612d625a803a9c2f0d444bf4ddb92420f0c09a8e171bae235c359803a924306b424289211807190c32383f0871704d41c54921835a389c6a1837306a218d4490861918060c9c142823f040a23446ed88a8980706b4713857f12420fac2ba85cf0e3237c47148c0306e937c601c8df31b0524860d68e270afe350c27a85cf06e612141a883c30c6a2e84715836b06da0c9c1428e2f12fe08144908df09c5f350c1938e1117ee08bc17d853f1c5b2f1c2854e2b835a12141f884271742389c2bf85750b9e1c646c18e2986ea04c409a850a9c4f06b4712cdf91365378e098803a9b6b217c1998b4c98ab04d401d45cf89e231521cac8b9145622c21c4c5b30b9e17346c1803a86e70dcc6da8135035a186424283951b6a16c41b98de3035a0dcc1c483e5090a36d42d8859f0216)) (q (ReplayFast.packedGroup 6 0xd241f08cf90af600ac71883f7085237745d083c30a1615345e386351a4638f2042c1a9090a1864053808f077a0f7c11b800b0b0a0f842a680db136a048c0298579077609646e78521114e0214321801d05a5229e5fa8de68bb306dc6e14237814e023c1de83e10a9a002c0d480ff01b6048c12c84850b3e00ac1ef83bb0c3206b411b8aa311ae23a435186c10d8608c42f483a30bb1176e45c88b5117d176624280ff0b3e153c28a8c8711aa0af461c88ac846f153407f80db006a00dc35b848501fe167c01580530a9e142c2ed85d90a2a2ecc36d8c8711aa08dc15e88ad1bf622dc61c40ad8bbe0e8a053c61904b20f840d484850c8238341f7800b0776153407f80d70056029c4538333169a1b3c35f84b51865029e30c8e111902020c05680a70a15229e12c81a9090a190470683e10a9a03fc2cf802b1c62190c2a781ad0c6a13cc45388ab1412230261cc8891256300e2a18708914f229c469c853111622c44e688be914f22a451d88d089e71c5c1428d5d09e30e8c1cf815705ad09660d485750afe350c2c084f107c212140d683c30c6a09645d084f3077a0f742a68dcf1c62192406b88a71c79230646089d311a5229e1418d5d14ea0bd436786bf096b07f425a44f38352121412c857f1a8606b41e18635011e13cc60182db18ee03642a0800f1c62080417a82ff1aba229a12cc1a90aea15fc6a183e1090a06b430c864307ca023c61c854d01b2035c007820102f6233c0e087190072096261cc54118ed233e1428d5d047d22ce118866690fb357417c43e1916606a41f0887d090a233c71543e18352121443e85b10b3e042c459853f035a0f0c46782f707c1233e45986350c8622162d088d1119e22a243ec87d035215fc44283e51166376a5eec8d9193d29be45888d511720c34721487d835a21f40d448b3835214f43bd8426910b06a40d6808f10fb121429f8c76884f16ec6d543f385ea095c1cf42779aba09dc015426f83fa00aa103c27f074506a610383bd03521512109cd5f0bc506a610383bd001606a4109854b04de37a2177c0571c15084e1e181ad040e06a41de82ef04260f862d08dbe84270f94006800b077a152c43e8025042603e41378c4d0b4216ec01d83e1149e22e446a88c5117e23242b28d0487c3190c13f83a30d7e109a0d4c207077a152c06881a9110a260c17785a1075218d45c483f308be0f6c1f088b3065631b446888cd1186231445888bf11921a94383889d113622844248841122a28c462b81830e7e30d439148b38e0206a21f9c207077a152c06883f3035122161f183f39ab21c0213bc1fd04ed06a610383bd05de09bc2a583f30351150e1ad88be87e703440d683f305e2389436886bf001a190c2dd803b084f06fc13543f3835a0bd40f483f317120f0c31a88d511a2233443d866d0d4a2114482865887e718641f185bb005600ec0fe8c328353081c1de854b04de0bbc1f980d1035a06a421383db005631fc17a81fd045a129401d4427835a0f0c31a86490b7600ec13e85431c8d06a610383bd0a9609bc17783f301a20f0c31a8885084e0f6c323802b1c8a00340d488b3007607f413c823e916712cc5d98e3c910b16c410383bd0a9609bc17783f3078618d4722863507860fcc32481ad0b7600ec13e8a751c79129625284b30db5150e0fe82631b6e00aa1f9c0d10b42186432183e3005616ec01d81fd04f208fc63f83270b6237cc36d86a30e0e235445888a9038e22fa177c26f18721dec01d4207835a023c10383f30a862f7453781ad011e081c1f98543110a192421382ee8a87320c2a1892085df22cc23c83351166150c17e82050416197c0158329020e003c1778e0e94df081c04781ad14f629ba5eecc0308f22f725f8c0d9001d29be1f9808f035a29ba442c61907e6081c04781ad110a29bc1068a8502f529be5ee854305ed22161f98207011e06b445984791166150c61c88849167152c1788666910b0bf4102820b1b5a00aa1f9c207011e18a4102854701ae151422a81ad05ea23e411c800f1132221401d4207995a36cc04781ad11662c5c2a5826f040e29bc32383f30e022fc417886bf0da237fc724c1bd04d529be10388b31b6613cc31a87010b420f0c17f88b111a222a453788cc840f023c4598b1704de32b40d682071b6638961e186351c8922ce0478cad1b660b6c27981ad078618d445e8e130c8e080417a82ff06660c9c453c8a7116638fc468420785ea081c6ff4db38c3232b4321808f0c6a36cc58b826f0b4216ec46581af146e234212ccdf304b136ce2a28e13149a08046d94e138a8a151c23c80d1005532b60478e13162e2f7664b800e94df06243528bdd14dd2a0643086589243083417e44f3811e06b465684f3090a13d46a188bb98fe2a0470848a791760d6c45344f3811e260c65683c31c4a10a42798e4916a2325c4904e41864a2fda490c6491c8224840c9800e9243192431a89211c79392630c83ed1c21389665684fb00ee003c0478cad035a323c27d807f00ee389472484790a8a0f9c00d864904de16ec1584e258c320fb44438c7f1c490ac60c9803b040e06f413e82f505620772724cc7f0056389617a8201001d32b67128cac9bcf0af405682b6995b32b40478983035a379c64b83c30c6a003c641854504de16ec01d82071c8f0bd4722c2ff1c87233446888d51c7f) (ReplayFast.packedGroup 6 0x170c08a8747101612f41ea846d0c1936c6264848a9b5b2fd43804dab97322b625cbc56f172d35be6d886db04ae19926b1c6b504fe0dac2ea83a29abf31fc17b82f501a233726acc685010a330a669c67919a534a62d385a911b61c842b5831b0de134960da86b1198933f6239860c8857133438b842b19f31a1c5d9442b805605542154cdd840a00aa661c68508a215dc2454cb990be18a24f7c57913dd32b6228848a993b0c7c65c4c878ad23272509c6350786284c0424c77845e337261dccbb1875315600281b3080618ba626c3d50cee1832602c5790e22358a5fdc499181d2e86383889b10c2222c44e8849144a327c43d89e7121611bc11280f5092e2bac6074b91908e222c6614b4d89360ecc20149ab8e2e055c4d54abf862a0e02551c12301f20562533c4cd0a261782521cbe50cb5259638b84cd0a2616c45d987930bc122ae430888b148222ac48548c1880a003a40ec07709fd185630a81a310be2df230ac2390d12066c5fa84511a6905fe21c86568163219444f409781621854349809702fe207431181a30336217c69a8b7d08a22fd240ec0b10d26025c6e843af9c7222720bfc0b10d26025c32186150c6a0ebc3498623103a1be45a6823910bd02c652186810c82190c05886150c6a05fc311817d0346066c69a845108ae00ac45488c31172003c067807300aa021c14981b7012222940088964906b01fc46045af819e151a0bfc0b114861a0432086430c6a05fc461441d8e52204c20e417f91722e2c2e088b1051a235418688a90a12148c0db836114b21ee43de87bb0f5a1f1442b889d12360aa470482e502fe01040f486630d463534318870f021a0ffc1fe85af0e4a20d220fc30d051a0b9220ec41d083e11a425f4a438162190c71a465d88be00aa30bc7fd16e1185630a8084875f096c46888a9117228ec0db836114850c8e6ae81c78a96197417d40b1812e185c31a86810c86190434b869513021b1c36580d1016235740e383af11c60c8c70043af9aba0344551813506d60ebc6a18bfb00750ebe2d883ae838f034453380d1135e151c3c981c695470e7c1d1815105ad02c60588e11190201e416c4a959116237a1d7c5a10c6a0eba533ce1b0a8d26be6a18546812f021404b89af0c46268c533881d8c861afc40e866294cf36d437c49af812e021431189a3136a190c31a88d1115222fc45888ff836e28ec14588ff145d268e4c181a310bd26866eb8c5491a7268438448c19a8613fa45bc405078122b62a3854501a2113401548ab8a9e10e42a2488581b223e45f382f70a9a350c3c9810b08f6167a215c7930bce10ac2f24097812e1fe42848dab1109229e1668d6e910b025c3fc85090c86021401d80d7114e188c0d1819b0a8e15346948d4308a2115c63b859f001e04c444248a78a121fe401d862301ae207433388a708a218a440e88a70056042c17d48a784720bea442c10900a91fe635a8c048f2715dc4d747818a2a348a284c4550d661982103c36b040d13ce18e8b90812f18d43218885012d0fde18e86f0875f231445488c311aa234445888c90aca1a9451b87070366227444d88a11046281c445884116a6036c4f68aa1161e0ff433a88e4835b1ac43a34097812e02141d783f709e6151c2a281ad09fd0fde00480d911f201dc1fb857d0a0b068c70844f39a860f860d18622875f190404b83e109ba190c31a85231152230c46888b1119217d414581b7147628dc429885910b6169c2d488150ff21f0466a82c100920d9c3a5875d0f0202341d78c3c896b1d1c3d1827487c3025c04282d38aea32920d6c6230346066c1698598812f025c0d686430c6a0f84192829d06f20b6c29188c51152235446888c90aca17d435281b7147628dc42988570b4e16a4497888b10c2227c4f686f1187e19cc1a883671a920bd446d80f103d21ff42778c0f0cb50f860d686430c6a071e46288a911aa234445888c9051606dc51d8a3710a6216c2d385a911161f0455089ed058219cc33a8a94835300a467e40978c86021404b88f90a8a151c06883e1016322a446a88d1117e22c435289a2812f06b43208643010a18d400e81a90c46071c0cd83f701b2035c05880970a42142c1fc88a911a222fc3528a6687ef153423d8c7f04b30bdc17d8261042102c606c80ff0a82035c0ae80b10a0a0f0400740b1801e0f0428480b1056602da0e3c623157e071c40e8d24835b09640d688f90c82190c0428635149e151c06883f707c2188c0be88c51152230c45888a5051606dc3c943f78a2a055c1094259835a23e40428a4f0a8e034412c83e18c46068c0cd802b05a711340074259835a151c0688643010a071e311881d04b20bd41a888d51152234445f88b1038e30fa12cc239069d08de06c88e2835b08dc32180850aee35742bd802b0c4606640d1881d09e60bec1b580d90a82003c0d683c0846f18d404286430aee15ec0d4802a835b102404741a98a9e188c0cc81a3103a08e417d80d90a822354469800f07820fe406dc9f911a1023e01d80d70a99021612c8085069206a424283e1011e16141fb84291742373c12c8085069206a424283e1011e153406b885f066637745d081ad01b61bea110c8a90442233206dc6bf096a0bd2047c1a9090a096404283e119f215ec1a483f708522e840478dce814f22fc18b88b0811f06a42428259010a)))) (q (q (q (ReplayFast.packedGroup 6 0xf044ff888091d300a42ba893b1956387c6e58d3a903728140c8c00f0322080c11f45d3833a00a45a185d31bee2aea06ac5471be2035401d8d4f07151b460a785df1a9e3752365c2d102ae0e9a334c4570cd1174e38b814f127d173e2288c8283af1144084802a82df02140ed81d70da21c5c0b744e5910a345401d44bd88ae14243fc808e885703442a643239b4a00aa110cb310b9e1a8c68d41d7810a076c0ac8c7f0056075c0aa893e83b7132c66141d782de075c0ed8c8082b30cb4141815882df357c63f815900561e4c06882fb04c2377c1ba4159840a067411f4125824a088434180971c5104964548097119a192431a88d50646049440d8ddb0786174a092c3231172235404b82210d721b2c363866b11522334324840d0c6a1a1c553868501c2056468388bf02de23245c58125027210ac6da88c4885717b44f685651bba356444488930e4224ac420880d0b8e261425e416f9172341c45f88a902aa0494458830d1889049645c833907460d44092887082b3038445c88a90b4205bc6da8159171505be2d088b911aa17b42068635118a05bc46485a70b5237746ac8ad918a905be2d088b9085622fc6578dc7111215b4495816e8647235404b88a9119a18d46c388d5044219ac4548097119a19243438aa70d0a13946a18db511620c8c50b8bcd117d139604b8649119a22a446a84e501c219ac2f6840d0c6a231445a88c913da15946ee8d59111e22244498721140e24ac420880d1a4a26146b741138226171a45ac5b1075d071e63f81c689cb0344070866b0bda18d42d089af118a0ebc46485a70b5227b46ee8d59111e1c845038d2511b50ebe3c98628871320346df4221871226d404b8e17071202144548097119a19246d98a7b044215fc4a587011b5a22fc27f88b1020e2b0c0158333117108861c489b5012e19241c48a7b115222fc1d78389012e19240428db3116a22c416d8a7b0dd210344f788c9115223340c488bf118a150c11081b70516330462c83d50d5e1ee43df87ad10820aac57784e5155122d65fa8dad0df6217c35f8205166223a445a4a7b810a29ec2bf8a9694f7233446289b50b4227bc04288b7119216a42d388a9081a18d445f8a7b117217b40db88af19820a4c3dc87bd0d62205442b874b09a625bc3f8840294f732e419982051942003c53d8b3105f6035c61043899152025c466863511aa0e246c34ddb91a218d454b854f148238dc4474d878a462e842d088d10d4a22ac681c85314752e8646886a517421c1c50480da9037231404b88cd11aa22a431a88d10cda17b451d8853108e222c61a887b189a29041e6856f10352f3646c88de9563340c468466585161f8a261c8991b0e003a1c4c389012e0214324866509862e2c45c8ab1179a22dc0078dd181b222144a882fd0b7a082c01d4d6f91b612f44b2c1150b8d130e1c480970c92199438b84cd0b62144c4b284c30bd21ad46a6c14f0075199604b88a90cca23325e6cc8314f611446ae46659162062446a80a70cc9273e44780ef10170d7461d4665917e150c50f87af01dd0e2604b80850c920e2428788b7152e13f46a18077001e080c0cb8b3102f61ad40e0438991aa025c46685ed1152192431a88c50cca0e245e688b9139e17b4206880b0d5e261442ac8551139202e4648d590bda37742b2880b1136228444588411732008c4098d4c901717b44648ddd0aca1c1c38586b11b56223c44988491082202a6a6c8c9097a170a4e7c097119a22a446a88c50c9217b43328389119235645e688b90c6a37742b2840d0b42169c2d484c306c23154228854d1ade198442e8d4d0d461b0c4df8123139d35be702812d007531562f68c550d62248c6924c5591b61d2c3f88c549ab32dbc33c8dda98ab1e64325872101c22e64188859f111e22242a38a070f8602ec62a81f705d12f361928ab111c60bd406b820b0a1200ea558c50913430dac1b6803a89871acc261840715610e2626689a10e2e22e45e685b50b6600ec35a8388979b13346ac863508561a8c71389f48ccb231445488bf0cca2f341d7c8b9075e11825e6c8a911aa22fc6e785ed081a18d44d088c90aca37746e88d5f005211442648d6f0d461acc35a87070076226c06b888b179935be38c8d6e9ba315941a8870b113a226c4508a07111621046928cbb00461c844098dbf0d5e33026dfc8db097a04fc2e349a1899a35646af8dbf0b66268245acca1001d199646a80850b42374422884c90916153c45b854d017637a445c8357060e255445a88890d461f0c33281e905d137a66418bf09ba3168446a8dcf118a02142f686351ba223242b285a70b5222dc6ee8df31b8e32f66af8de9197937ce6e7889d1136281c4458d251a5137a635186b111b61c84070802b0b3e2cc470e4ddd8cee31346edc8d913d937462d08dbf1172371c2b7856d075e05be18383570c96257438486b102de1ee44574dcf96de2364669416f908e1f145b787430e421e7c46d811b05d205bc1734dc79c7622e26dfcc7f1b7e23e46558545001e115410687f905f6035c01d4dbf8f2608144748ca105f6003c2a08c829b6f350c31448b788ae22da191c0d1064536d66a1883500fe371a27cc8350055056628c8575127631941098df119561b1c35f871701f2048c0428159026613e4038c071001d36ce34184510992160c245480b8b8a) (ReplayFast.packedGroup 6 0x2a9c22b8d4317dd0afe06a8097024a191c2ba8a4f16a20b4a158c9210d72035c4ff4237841a2434441866308aa00943358db7122616f40be89691195071e22b888101a216042a5412b82b2350c6af832300560bcc41a81c7010903563258053012e049432386350a46233446188d5118a17b441880d5116204ac44d87070e161a8c11b8871117108de1a888c511aa230c11b88c9192619ac158423786a237442d883af098504ae1e985ed108e222c48a8c4d17ae32740c1873b0e7e1fec5888447102a0a4439183fd0771035646a88c5046e22e456288c50bda22e431a864711860f4c423892f11162454306817d0cd6035446485651a0a1bc427788bf05fe015c5cf40d58b620354095423791aa08dc44d87070e161a8c1a88d5f0d0a0ac66e884c2846f056416d829d0c6a191c46185ed10620f4c423892f11162454626860d02fa089c33582371142210445a88c90aca1bc42e284ef05fe03b402b8d49057e051c16788a4846f1c1c38586a30d620d4461d84c3046e22fa151c1831bd5076e15184ea835b2aec6d5416f850e0b2c38b8b43073d014e04b81250c8e18d429188cd118623542f6805311a219b4352816f118a06b445881db117229bc67183d1078e223c4488889140e219449580db0cae1c2424d86170885076e46882090d4a17b446182db1156214c44d80db10fe1c2424d8251024200cc3a3879f03b5082651888d917ad076e3368be5120e196418f88630e7621244f841ad8d4a235433681ad1172343445f82cb1722344a0d6c6a511aa1684455889b0e120d4444281ad1a8626bc4568e130a8a13fc06b800f1b1e166400d8449056106b6014819d19c2150a0b7c8d10d4a233446a866d07a6324c525897f10f6126c090884510722144128887e80a723542d0812500a605bc45881db11720a340d68d43135e32ac2a280bb08a2115401580cb019e00ec00786b504fa082472489ff06a219ac6c641ad917222c404b88cd0bda049432388c30b4218d410a868711d223242d385a9035a223c42489f105aa15ac18742d591121f0c44787af119216a42d382150c960c3c146830d06c226fc534841f0d62039401982ad0f3e2eba0d6c5a7116222e414685a1072a153c2b485471b5606b405d89891135076e45888d50b42191c6db86870506021425e819105fe0c9c11c828b117e150c07787af0f760aa462c8057035e309416a416f80a616840928647012e05bc6a18cab0a8a22f422884f882df04942d0805302de22e446a8097119a17b432388c30c6a08540128687050623a40ce80851192169c2d48d8f114a076c44788931092281c42089f111020c3c0a188970ad6172c35184b700522cc46d78a1d001d0c3e39d8ad90e8e1ac471041db990e2e642d485a7035a1cec44e8747140e1ac40dd8cc482df05646db405391aa025c46685ed024a191c4618635118a0f4c0b780531162076c5eb867912e5076e45c828d0bda076c447884910461f8c4f8891509aa134c0c187230e7e15bc0328b3483b722e4146830d07a617b4378856d03b61844422884f0e6a1ed427082ac83b7327439d87970eda0a3418683d30c9617b4291877d0306207c58887e30f8e37ac08d8b370189014e0b788b9118a235409286471186025c46685a1038a18d4291829d03b623241d785230c6a04940e28097119a191c46188d5118a05bc45c829d03b623242d080530257285c09541db87a617b46ee8565192619e418781ad111e22244248823140e1f0c0ed430f87a617b444e889b1092208c50387c503b724540ed84e6825702143c9812a80a705bc45c88c511aa16840928647004a067418788c9035215942a3854500a60efc28585211bce0bfc11888ed0d4626fa187c215053a22e409286471186025c46688c507a617b42d081c50c6a148c06a888f111221244118a070f8627c448a81db09ce1f8c2b782991679076e2f984d302c2058c6628705093e0c3c08d8a7a81ab0a0c10a829d1172191c46188c507a6071431a893b1956174c45f80d5195e32ec00786770e86057c598878b0d4606346e68a3482df231446a81250c8e230c04b88cd0b4218d40b788b1158623240ed83af8d8e1b243438aa9154d076e0ed83ae95870f4c2f685a70b5237742b28c93158619e44478849104633ea561c5ed17ae327439d87470d622784429889b199d27861e98847125e33ea0edc4bd1162049432388c3012e23341e985ed0c6a08541418191064e22fc0ed89cd111e212441189f119f516be27784e700ca27820edc4bd0a9e159447c88c9001e2cc44ff86bf0d82035c2f3812717cd05be46288d5024a191c4618097119a16840ac816f0cd6324c1d788c882df049432388c3012e233446283d311aa17b42d0863502de23246ee8565192619e4561889d11362124411888b122a13bc378817d1a0105663438158835b169c2d48b991b561cec0d687088323081465081908257076c015812b0b5e003a3bec3d30bda32740c1873b16221fec39a82910e360ff43be8499088d2b0e2d084bd02de23242d385a9197a11446f4854c9277153c5028955127622fa55dc679172922ae2d086a511552aa63c985e701f2151a53dc6e509aa17cc0b08163198a1c1435882ed05ca1d040738b5a825704ac4ffc50913fe00ea50bc00d1afd27fe35a813293df1c5c49f493b8e2e1b4449f488188ae)) (q (ReplayFast.packedGroup 6 0x9940e142c794160b1a347c68f11b221ca210c01106c2108211ac23504720e8a33ec7c705cd185e1498307195e0d4c6c545d5895a116a2e9c9590e01173e1bf83810486043c48e453d88de33f21a5c8ed04620d2a281c2cb1bc113e622888f089c72a9c284430f8bda1594378888f1092313444487c310460f4c48a8c9309ce13bc33c86e509a60b9c17280e502c60c3a261c1550bcd12f6048800e893b1f7461f425f8ac613ba0bcc25f02f2070a23eca0710fd054e28f82cf00f2054c5564449833a00aa223c1bd1b11104e54381dc87eb08340bd43b98202040c15c43af94921be21c5c04500d10c3e169873a85ab06cc5bb896f093a100a169cb111b2e1c6a15fc5130bd10ac634285ce854b1bf43638700846f04d45944221851617b40c48a3b01b6214a0d6c26105ed06461468734825709fc35a85d4824b35741b583a281b7211c3d684e31029033e0048082812f0b2c0ce81dc80a718d4092864700a6033c46188d1025615fc4a588bf012e168453e889d11421d94503884101b606440d685031b4506b62d888c90b4213dc27f851100ae22940a385c90826028a0c8c57f18d21b1c042850309ed025e029812b0afe033c46881250c8e025c2a3854508fa02ec5a886c70e020bfc0c888b91aa608da0c8c57f0a8e13fc27b89830a220202095c0cf11a21a9409286471186025c4668b8900a6071431a8523118a0f4c0c881ad0b4229f451b8831113a226c4248823140e21844ef891510e6036c0b0866b0ce20ff42d888c9044204ac45c422185b6260c45885af0ace1cec3cb87fb01a906b631a8097024a191c02980cf0322230c46688c507a623445c481c5044222e40d688c9046e227444d8849140e277c48a887301b621fc0b0867107fa04ae095818d0be61e1c5a78814846f08dc45c41ad918623141e988d10e223014458828d046e227444d8849140e1f140d6887301b619ac1ff8b710dfd08de3528a351691088631a8097024a191c02980cf0322230c46688c507a623443528b8905b608dc464822114fa28dc44e889b1092208c43089df122a21cc0b0866b0ce2260c45885450b5e10e42b38d210cb5092e3cb8be48443231446188c9032223341e988d10d4a2e240e285a70b52151c2a280d1087225d44c188b1054a30fc6dd889d1136062c5038861044221fc32d89350496236a152c3510a861c4c195828714e908de63680528323231446888c3119a07142a7885f042a0644110c3d3171230fc6dd889d113621244118a0713be139c43f89e102c217ca0c8c9b50a8504ae146818313c2278c40a40d597ca2752067c0530dd2049432380970c6a192c3418085019e233446185ed01aa04ac45c81910442227445087af10820a94458828d046e2a34462423790920f4c48a82370c190a9634180851b5a319c3678cac846f089c14681830fc62c44434867d0b622c3c464422182560a920c8c57f046e2312095c683010a08840c886830442356a06ac1250c8e230c04b88cd019e014c341863501aa231409588b9046e0a9444d87c50a8e151405d84511b5a25144588713117e0d5c70142a5917211845a4423787a6192c374854f10be15e410a88c910e2227444d88a110461b7442084ef161e17140758b08825704ac65c422190be14f4718419188a2122c36786f8819f025c46680530b421a0c09281911956151c2a2845108aa251435f8e3313fe00ec00780cf071600aa0c8c6471186168406a88c507a6071431a85230a9e217c2bc82151192169c2d4812b117206441b085ed0e12227444d88491046281c3e2861109de139c66280450dca134c53d81610e4a0a940328773169506462d0885f01aa231432388c30af223242d485a7042a160c2a785ed07a61a0c32586e9038a18d435187050d622cc43a087290066236c3b9875910de1e7c3d48273136a22fc0c887c70f96212441188410c22183427784e70cfa011458e80211992060c0e3c14700cd064609588b9042a191c46180d5118a0f4c32586350a460644458828d060206b417287d703ee00041808e030706051406241ad908e20546038610832304ac45c852317ea26540ce89b5186622fc0f4829305da0b9405d83050a9a031422b803d807a003a095c2830d0612f4199819081ab1a0c042857f0a8e15143808cab0df213fc22886bf0b3238cc1998dca80a7025c31a852300a603544668ba111a9035609588b9057e232431a81250c8e230c02988d5012e23342f6883101aa13743258523038e21c444e889b1092281c44587c5035a284c4f88abb17321d0c393879f046e22c427f881d00fe0fd4440845100562a9c0078203044108de3b9828d1b8a107c3f1804d018a136c016800503ed06b6423888b13e206b20e3c8b90c6a153c6a1857d0b0234143438283117e0214438889d1136281c4458881072a067450e881a825718d406a8097119a17b416a889d140e212450981c70256374400782b105a504ae092809701aa235416a889b111618d446685ed113a281c4248a13038e0c3c09586b30d6a00ec09a8d9a8257049404b80d511aa0b5444d888b0c6a23342f6889d140e212450981c7061e0afc3238237001e03646388c9712a200ec22884cf134209f409588bf1b5e22c433588de861f153c6a186f10d0e0a0c17f819085ab035402987070e161a8c1a88dd105a72264261800f0d0e) (ReplayFast.packedGroup 6 0x2b560c18001163e0a9c0788ad4969719145a542558e0e0954385494985a22522634c7990e3e03046f549a58d121be430e84851349317e37e858f1631121e24384f698ab0cc437d86fd124a1a7434f80ff1c36066c12c4c518ce61bb2234c46909cd1076008841c89372614357849b0c6108ae344822a968324bc5a04c4f899a191c21a4a71850e191c5384c478516283a610c5a110e130564118ae693bb13444ee8cbe97db16244a24b3186b60a2c07d4acb8b1213ea55ec4cd085d2ade3898ab688ff0cd45be428188fe12142f340918a2e005c167809301220a0400749ad80c213a24d3c2ff185522ce03f861a8fd70cec3498c1487b3121415e8e1b09ea165a1cec43f0d4e195a1cdc93b0216188c24283bd116600aa001c88b125e134461586ed09ce08a407884710e761c9c01187590fd621bc4d3800300ce0a841cd839d1029000e001804307b1269e49784d109ce11c440483d3078a19ec1cd80670086010440a865113710e6e49784e708e22d4c1cd871a91832f7c5f6485f99321bc22fdc92b197d17c60a385bf8b4625ac65f450781fe2cc2281c2fb05ea04b4610412986c204a2257c0390511120e67880a2888f26741ad8dd311390dce1b9802a88670ff41ff88dc87b716dc6ba43338df61be41998a60873b17c42fd867a87372f54147867b073317f440a40fb862e03ea0f1c93b1ad502be28b80ae82eb0b4400b817503c902be05782d1002e02d455e806f029a078c1cc839d1182142a1ccc1e3015e35d20f1c01703c6191c25741e3815e2af40a6801705a202d4037839d1182005c16880af157a05344d683990736078a1cec193088e00ea0f1c01705a202bc05a807d0c8e078c67b439b801a16fc029885f1b3a11221ccc2d100f2054455640af8c8e02ba13dc097005502be04980af0a2e0b4400b807d00f20294140804f04f610142194281801a064c44b89a70076101c67b427b809e0f6c5a1802b05022b2c01c803504f607944b4839c83ab2d0c6c8802a815f0b4400b82b903aa07941cc80ae83ab141c16882bb03aa064c15c85030736070c13384828a0f0b44057c017015e141c5564a31908e327c0c18a31111617bc52089e70a7a0a7c18f88150e7e2c2c2b844a7894e12cc2f44c3d808603c44724c3b8f7603ba61bc8b913be22c2619c68b0c46068c0cd8d3508f600aa5f5cbeb118920de34388370dad30960d1861e983b043c071814a983319cc33a873e81ab1e6c3ff80d4981f19042674add95ba019a602c6970db105d648e817503852fee117821097df068416782b697d7230c1e988cc971b09cc5c64be392220c0e0cf802a85c70c0c1bf821705c52bbe1368aee8fdb1fb42014bcd874602a41cf4bc1988e0e8a5d2c01718a12e8e28e8bc0974324ec63d4b9f833e077a55ec2d115791f9e0cd862288df12a43f3897e88d311bc23485c2972b00642184b2183462c825c8c6e505cd2e1e28d8ba296b712dc50041998332187a5a5c2cf17c52d2646888cd0cda235259bc14507010576708832d045e0bea082c15d0202041427d40b18162196a514ca290e0d2cc663b82fa965308143438662961f080417d4b098cae02c43844af18bea1962577c1e904d52b9634087f893970814345866691d71eac50f423b847623ac30e46218516272a08ac115070108ee310823b0c39221604780d7110a2484007408f806a00dc0474ad983460af2565c1c303c906b60d682fa95871b7c36a825d051128263848a0910fd23fe31d88fe9553260430e4a8d87c61872493c9270de124de5d289368ccb199444e4a8790461f8c2738297052a307253dc2970e450ac61068a7b1b4e1acc01d80d705f60ac463f4a7b8d6a082c6d344f989f200aa536c69514d90fd60cd83f494eb00940d18910934731fc64082b9034601e401540858d12268c31180850c3d138e3718a2e84470a2c11184e294df159c0a185c4811f115c04747938e161c1c1a886a31131138e145835b0f2510ae22a842b09c5293e22b820d001d29261498aca940b208c274477d925e222c40a8a050ef9088e1118a2e943b21943f04a1787d200aa509c73b0e3601741544979899225e24ffc0650ace13a206fc00901bd27ce3208d3293c70ce469e49bd859e364a4dcc4d118bd26566d089b88fa71c444ca8a611ac91d2638a87d3137a24e2272c49f0e91036606c84e481bf354406f43f386d60fca2ebc63b187904ae2eb812a93c318e469248cf8052233a45dc02911751aa62fa86a893bf0a3460c40978502025a4dfc69b1c310fc614683f0935f118c5fd4989807234aa4bfc463181d25661de8c4e927708f4637491d85a233d2487c6890c3d23ee09f85c491e30d74358870c8a131a0428448358d12187441a861e91db0d5c51a8af11c0523a644e88230ef922f636f8ab3099d22d615481910f55079e4aa8c3716d9078e44b81a103ce078c13d81c2915b18ec4fa48ab83e6275244bc19b18f92206242861c90bf079c0f1827d03851e2e1ab878a909f066c48748359c1a20763bd8c490ccd1e2e183828d0f15206e1498beb115d1e4e3f180ee8f17018c07dc9f301dd020e02880fb01051e1e31c8c9e861f18dc187477d8dca23ec15c46dd8bda1b72110c63904411c1624484810dbd1bfe19c810905711b761e986c88d9f2b945c346c9974a139a363c23b056d173e0c185ce8d73))) (q (q (ReplayFast.packedGroup 6 0xa3446384d113e6184414387351152211450a49f3865622e449c89b5118e1c4c56988c509a21a0c48f88b1051a0f4c2f684cb1a961b22308c32b117224e44da88c70e262b4c46284d10d06247c458828d08be0bfc31b83d30bda192c6f686a315a21cd43738853108a1f34654862b0c5a18441fe816103162b5c6348b7105cd23ae49c87130d0613244f988cd11d622a43238c6291d706242f6871315a623144da88c709a20cac45c828d05fe23aa69ec64719152c6e58d801493d71a4c49c89ea9a77161c5dc4cf3850e33ca698c1a1056d1a8668386a10d3224e2679c2d119e519163228d309a67033401549598c8625da403c07d19ca06746bb461587ba13da042c90f010a201c344861d103a256423c8e0d14c636b2042c0850c292a4e49c8ab6846308c4530449389261712301c2cd193d15c610282fa85d70b2c4c54167805634e44b0404d8c061f14445830d19c61bc4113847315260d8420f8163009a07140c48c5b0ca6180c4458ce3061a1bc423982270e760a3414e82eb102a2e2c5888570809b222c671830d0de211cc30182270e7e0a340b38d33009a2052549c7ad15250136301888b19c6089c18686f108e61d0c3cf873f0f121c9c3b987c5051a063c4f38deb009a031401681191a7915c62e085709a67222c18686f10ac2338c23987c5051a34cc69d4d3d975e107a69dc16710290bae445830d19c61bc42b08c1908e61f14186828d05d634cc40a42eb8bfa19d41754aff8c86322a175c7c515fe194c1754d338a522c2c0b183f085d72b5c1754167844e36040b3491b87da22f2301c7ad1235059e30181669a5709fc38b8157193e0e9449d8d829a4b0c2c6f54d218a2e014c21b45a591163272280c5a50a012f4e3398bd293c308e4083802a92472784358835d1245324633b8c91189931260a0831b10bd267e4cf8c9a9787131c1f4843692b3243c344881d0c3a25641f483df007231245e14d1d80fa1a7a050c1470141346e3be88529a33053c63d4bc38cc6199c25684588e3b018c38e48b389a221da367c6cf12851bd6447829306c231aa34fc2bb03462f0c15c45d38ba6186e53183410d3d174e2e9869d00fe0d0c30d45d391661bd42e948b389fe1bd61f68dac8d3f298c0d182bd14c6068c2c9869d09ea188a1ecc69f1166298c2bf86f503460f6431148b3930622cc34e43f78aaa0fda515c2691bc5016e2ad805a91f723ec51546db8dd22d221c3c38704da1b6a54cc35f1531290e52189629933101464c411586be04525d1c40507ba2e8a683c717050e341a5e9c67514fa30fc5e989f89a2b34e46324d07899a347254fc561153d34065d98d3899fb34e45c349538516254c3104cfb8e66329a362c14f0e2e1b142658c7a99ef16dc2dc803a99eb1b5c55986b68843004421040038ab6000a678c2851a710e6614a839899c307bc4ea4ccf8a3e3172662c2850055330e2e185c508da2762611c9850d5e308a5f6c71117d932f60c1861099531abc4944c678b5a0d7c385494982ae1c5c4a44bd583f205ca58cc8f30dc627d20f1cb1903c6319a59fc183167e2f52124c49f04921d1a350c287099a191c53886df0d061a4c34d89750d4208de2618155096608dc1d1826900752ea62d48ca8800724bc0018c28967f1b8437280da95cb2cfc307860d03062b92596c11b0242382247dcba9083d13962878d308907146c27d8b5f00e1108624184e8873b2cb427240dd8c6e108203bc5f50739003e03b800e819b033400740d381a6003a036c06d001d01be037800e80a30144007400b80160372004c00901b914062a888fa820701ec2c5850081f3040c07c850884d7082c135417b833605ea04ec1b70f761e440e7809d0589225e44b807305710f6e28983da91f3155447c4cb9851617b431c8b04893718e40db878f0f72214c44d81cd023e278424d84b4987730ec62c4cb7806a04b2472c28b196d0eb629a853301ca0eb44724b198dfa164c58c4cb783122aaa475c73511d525f64be82a6955703bc18b8aaa98d71eec1604345820e08e415a83448d3f355c531869f18d5099613281c0995b168c53e4acb887e35524e0c35310e90ebe4e08589075e2b2a4eec55113b932ae01b80350d6d015602a800e99430d846fe4803893207d43cf8803006616b44d74c9f82ae1c5c1d34a6d8c8229b2639c3e50c450cf6530833d1a31278e0ab8713059a0cec1d389e3050a25d45308c5493d716244f547cb85da1f2c29c4c55867630ce38a8702986331cc29a484f801a213a5d5c2890db10f661ec870090df21bc33f491798aa1a246338925122e042c619407380e6003a403c69f184908ae242822a8f97201c3e5406b8142028c01f806a95cb1c7c1e5872090eb0a4c43a4a95952a226a527c663095a199a513c665133904b617d82f5025a0dd247cc5a3144d0ee607f802a82b70ee40ad405b89a230a42738cb700c2016c6184509841a0bea06cc5090d022b9459486610cc636a452788f91972042406c4afd8aaa2eac54144c38e2e130a2fbc5f715f932661ee842c8bb7176c46a4c979a7235ea4abc61f0c3a068c4ab4c8180fe162c27d49f79852156c4fb4c7d86da0bd21b9c2cb111a2d0c1b94c7b9aba0db41d141718f8e20bc44782e705ca14cc3798171076e119c10e8ad698e328a446a4c4f8a3e005c6274c6f89a233fa048c4050121) (ReplayFast.packedGroup 6 0x16842d188c700e61a8c6a785db110a035c1a8854d0a8e3334228865f03520c8c053407386f21c6446488d5118a014c2d188c70b52169c2d08565011e223c444889510461ebc3dd87c30e66036445c85db06ae0c1c0858131017615342a3807308a206a40af802b01c2074c46d824f18d20b920e9c76f163a031402084e8826322e463482e680e722e41ab88d506f225442a6893d0a8e11440d4802b00e60f4c68b803b06de163a085c8d511720c1c1ab88c90b460e7445840d983a6075c711813101b206a408582f683af336c441820d1652034417d893b0c51036671181310352042c06c41d39b460ac40d481310a9a11446af8c7f01b104c606881d717e103664a881ad127a04c401d408f9192168c46385a111aa23142b289cd12aa1bc445888b90632368c15880d9035223346438d290482109c01d888501ae023c0984053933a23142b28d0511722b14325889d113622846c4884910461e444458841118e273437686f1142217142e188b10cd60c644528139096e11b4158872118b60df439b880d0bfe182c1e1860517d6074c02988b70a2e348445486df00de07645564539953209543a3404b8a6614e408d804a958b0c6c6ce40c39a66030a4dec4fb09fe143c6294669887214da27cc9bd1b29131e46a88d1119a029c71f4431898e10c2215c29113850cae331832b0cc101b6036805483af19a427c4131826a04c42a681d700a9109e213842a938b22e44e288d0937b363c2428ac519ca26f463f8d4087b30cc41ec4bf385262fca5c9cad714e7352c2a9853688171964205865691af169c418417780222e4a0adc17717f502ae055815a8eab29cc0fa44878eaa0232227c489090d0d3e33088d7089e210c015410b82160d3a699c76d0e752a96552802a8cfb0a3405f87e30cf92e9609f835f070104165d18071097a2e9402a812302092bbe141823e81e711ac2e2873b01e60c5415448998d02198c498866116d2367a021c043113118f60a2849286fb24bc42384e709de1b8426a80670eb21c9c11282290c25074e31e849300260df40e94ac580fa37d255bc0070f05296e6c6844293771c0417a820514c52626148872292cf013456246bd9536236a35dc325057a0ae416581a68d33305c470433b8e260cec4b3459386762ada06fc59301bd185630a8ac28b1f0a4c1838a5b13760b940d78aee846f1aec35e87170d3225d449c858f046d256614389588897133432086d48657082c102832b0076112c4c48d32993f0a1c165839e97ef19dc390494f929e2b0a15ac2b509f52dae0ab851b1a762d0c5fb4a3d850e327a078c0f1064122ce41f888f113a28f42e186ed0de22dac2368d488c03222c40486008ef31de445743599166231213dc1bb06b20b02093c4c509961c5c0b78b43127e049c0aa896904f50fae32083eb0a3213345b18437033e00625b1c5191a722d8a6d2c0791221368e1588e228ab310ec2ac8532956b0b4455a4da18a2a2ee24dfc9bf14c11b2e14386ca9b3b05145114d9b8522030a628c56918a1365e09d835f0939364e598805709f530ee1ad8c3a9b23319c5de87469b1b1c8c3ff4899807e0b0a132c03b098a16dc3c041bf837e07041328267113136262b2889b114221046c44d8b808203940614d898b8a051c0014c1192561f7c608496b8b4625ac4384d878cae196421f8441087607c40f981ed1b021cd440f8d870e4215744d64d8796e2236c2d68d089b030a6c16f871f0e1e16b446d4d3789a21c7268cc7230f3532be06982f6962b226c404889d1046157427480e50a69220660b873a892b125458a40a1802202821dec3bd0c391a5634a888094e71e6446d48e780ba239a297ccaf0c2e223c29787e2881310245394b0f80e212f405a4819845e298a06fc59114c615fc19a80df161d070e0e181790d6a198a24dc18905160a9c40c87ad0cf2126a619cdd5098a132c68c803a97a734dc38443438d522f4a084c10906860ae2565c9391865102e0f881ed159500de01b8035081600340e14d7f8ad617126bac07d14c61bdc6ba4d7b836e282a58ac747162935d61678d909587003c27d43e78b221a641f38db093fb23242d085a313fa231a267c07d059e068415d44af958622f425784ce945f0fb46ba4a0b997e282c5174c1d983a0e021f0c07f07c200aa1a2c3450c452d963208b649aeb1a543124d6f83260baa6b5c6db0dd9279e46a89e71199355663487349aa319d4339873a9a9714ec29b8b0b0aae1cfa130c03b12d209840bd4af583362f224b3c967127d2a76145889d113622843dd888b1082304c1fb86f115ea0d9c54e81bb13b52cde18a8b36963321443488b189a87020c471422381de1eec1114d318006226a63ccc790259333e1928c7c972b23342f68cce8a3f147c5ca4d239a722fe2667c8b9117e206c4544c69852622e2569c8b9119a29ee2f68a48829b053404980b2942b01bc15c49f385ca0bb40738b56936b147c0ab8c5d099a348c6958cf6923f055c6674339859634c432181a1067224423e7c50f0f9d23ae2aa8a830de214cc29a822908ce039c62d4611852a29ea1e9cb7900a90cae106820501a60324227802a84571a0c389891f116208ac19588eb0df508ae3418713123e233437c8925134a24e4321847b04550cae341871311861bec3898ad3118a0f4c2f68683123e22c419588b9136a)) (q (ReplayFast.packedGroup 6 0x23242d385a90b460fec46885ef19d622fc1ab8db9187e227444d87e316661f1443084d50c5207c40f988dc8c530b944ea830515d518162bd85190075155e1ab88bf0a771c4c29bc6fb0df2160c49c452b80ca208c3d784ed0c162d52039c36105b622fc0398878897319ac468866f0ce217fc5a4802d07f617bc4648db919420d8444e889b1146342450387c50e6614ac14e8ceb117e330429b84b9163a2c443d2873b060a051434782e4897307cc25c45378c0e29fc2f9452b8bde328444e8b330f5e0d8468488a30ce219bc458852b1622239c39d830b071114ae2f781f3030612e60dc874c88bb159c4d643fb85b631a2016c5ff169223144a5802c81fb1f34176402f98d2342a016c5ff1692231446886710cde19ac45f802d0afe1c0417f802f11720d5c22e84ff09f603f41fd445d917e22e41ab88d1187e228c39982ff1192109409784f70a222ce4452442583a638542a5412f962e29346fc854681fb2c5c23c8b51025e151c6d6842501fa29421fdc57f0a9627f405d8d530e1500be2bf870105fe23444c18335005e028445243e794d60e2650188b085bb14744b040a18afe22fc2f785ff119214440ec84f711862d440e989fd0a3215ec01d824114fa18dc45188310a861ccc4ec8380805f22fc2a188c9013215fc56087d512561c2c2d089fd0a8e11e404084fe805b22fc2ff8b49118a2344338866f119219ac2d182dd014200bc1ae870d1142210401683891422090401d85a3117e0d7438688c511461ccc44e87af117223442f788a505d2260c1988cd914c608bc1be43899192168c45f835d0e1a228c39988a1108222743d788b90bde030c45288c51b820ba44c1833119b2206464442e98b4622fc4588a270b622cdc170cb0b0e7d030e45f8a11119100b62d1835d0e1a226c4308809113a22e4468854f0aae260c393873f11621dcc2ab85ef005a149c5ec842b0fc500b6016865b03de2c2c5398d9b0fc500be05085ff1692231416e88b91192168c45f88d10ce219bc2f7866b05c210fc383889d11361ebc430865b005e153c2ab870113061d0c17f88b10f3e07d41478163054d00be46885a30e0e226c404843f005e22e4299853705d213640a280c285d3234421f85a30e0e35c444d84b91012218446185370cb602ec0f481d9066a0bea170c0a10bfe2d2446485a3117e2344338866f0cd60b844b68cc285c3168c45f854f0aae1c0439082ff11b60d7c09f87dd0e1902862ff8b491192168c45f88d10ce219bc33586ab0d5a193405082e105d214dc2a785570e161c0439088a305fe236c3998ba485d323242d188091bdd0b8632686ad0d5623242d188bf06be305c39d85570a6e202441e8cc28143234432686ad0d5617fc5a488c505ba22e4338866f0a8623242d188bf0cd61c2c44e889b1142228c3b287af1012210439980a11306153c66140a18b4622fc4588b3705c21d0c390814715821ea446d838505fe045c13987010142153c1c442e18b4616c459b87210e7e236c5858ba513f614ca16ec8c9117e19b445f835705b623242d185ff16922344338866f0bde19ac3e288090a760b7432a86a70c0a153c295870105fe0ba216ec8bf06ae23242d188d10cde19c429d870d113a218440487c505b617fc5a485ef0cd6196c35081f103e6153c2ab8b9314e61c0439083a9017e0b8416e88db0c520fec2468bf5118611741f3453b90121f142d186ab0d5a193c32686970aae1c8446d80bf0a761b9417646058a6a181468446a78dca14c417646a18cb614cc0f984d717251a5e35586ad0c9a14dc05f80bd0e791a3e1c181f104e51a3640487c516fe02f45c843fb8cde19c439f87210bde0b94173865503e207cc05f8ad71616236c1e383fb0efd18a645f88b906ae19c433785ef119222c414686290d1a1f141728e030c9e14a4684468d917e22e433688c88c530d5c314866d9136250a314c28d0f8a20241728e03138e07cc26b8ad68c0b22e414c89c48c03202430084410a6518064048815176a0a6456b45d18bea1a9c49443eb833e2bba081c3eb0206260449843eb87d62d8c34b8b648b7b20241cc8877052e270c02545bb8ab6134430045b589a22ff461540b385a20e9c08380b28b670a3445a41718dc605c216ac63905a916c61478ad480971b94025432b99b60caa2cdc0251395148e291859a8b3b148c2ce45978a46165a004c5230011002e291800a8b2b148c2ca44598a46116222ec52308b9152e2a588c68a8f151c463459197e2231a2c7cb79118d15f62be88c68b03160446345858b0a231a2a0c541118d032e06588c68a7f14fc46340d181a2231a06bc0d7118d15fe2bf88c6889b113446345838b06231a2bdc5bd118d15e62da88c68aef16cc46345758b62231a2acc57b118d15362bc88c68a8b15dc463451f8aea231a22ac455118d14662dd88c688af115c463445188a2231a111c35b04450b5600282d48a2f134458a43af8e220eba216c23d0d8d109e336868e82cf14640b343d38c862f8a1cec4d10ab10df663e8cb686df147c216433d8e2a0cf20aec02902b90c8e2878c988207147408142b18e2a1a820eac2cb03a907662c88bbe83af1a3461241d38a8a231a088c111029104c62a688c682171b6436a827f0e31036603f89bc80db12f4036408f83722c42039c3010ba1014e46488d5118a15941bc871900a6) (ReplayFast.packedGroup 6 0x22fc00488c911a211cc25788b906ae12e41d587d48973051c6658b2707020c1407e44af8012233400580d504e2229401688c911a20f6446a86eb117e119e0a3845d8a86127218bc2ff062e1c0446a431586260c5407e43c98cd6117c236847308ce19cc46a83350e0215fc2d185c70eee14ca138c00b118a229401688bf078a22a446481470dca002446883c9093a30fc114889d113622844518823111621043998cc9070a09c4257845d01f912be2b28d2914210f260168542878b0024466866b13320352123c585034d07be1ec833105720adc07bc0830a55002e00588c5005a0024466866b18d20a2c45884cf00fa0f6449887191b1e0fb47088619034612ba005c02d00122324468800b01ee11cc2b380fd0a86091c45f40f78012002c46a802d117e23440f780f70a86091a1d5c92b187d091e61f8cfb114507be01688bf0dca1b8c468845f08ce11c4273881f125624146dc8c3f146a196c1a888b903d20cd417a40f7917e23242a186e50cfe03f4434886d10d605141858811113a2284411884109ce124c1e28610801700b445f86e50012232446886e90cea19cc2b281ef05b603dc1478291139a223c4448893104624ac42089ff1532002c59d835d079103de4648565119a23444588db90a8603dc66688a905fe2fba07bc543052a06dc07b8c3e83df36e42ed40fd804621ba016cc69005a0024466866b051622c45e48325059a2bd44d18a15004e03f4380803503de14aa07ec28b11620024466802d059a0c9453b866b15ea28544d183e30c3a22a407e88c50dca1b8c46488d111aa159468d810881fb31a40168e4101ab0a2c458402d801223343358c69051622c419280d5005a153c0e884b90cd600244668c69051622c406a802d0c36074470d85230cd600244668c69051622c406a802d03a2153c1928029090a1f9c07e825883a315f42c0802b0346233c1008e11028731cc007402d81aa00244668c69051622c453b88a9064a0a5c14a88a506f22324468866b1306235433a802d03a2050c2b58d510e360ea412382f70a96151c25589a0848f03442c8819b110e080446741d1919216842d485a70a8e06dc1d586350c820424461885b10ae00443ca889f03a230fc12384b4875703444ab414391a219cc1458293119236e453e8a291142352442081431afd00b6468837918d20a2c458866b1306235446485550ce60a4c2d1802d1b7228a40738d48821318d451d40d5918a232414588b118d219ac084898311aa159400488cd14ee22a4192837901aa0eac15e84b98a5603f605d802d919236e401640d5918a232414588b10cd6260c46a856511a219cc33a8009052e0a5414988a5119a36e40db80d501ee16842d485a7187e151c1b380fc8757231446488d50aca0de4372805709d2208c159c5a31165042600488cd18d20a2c4588a7711520c941bc866b021233ac46a41098a9e2314004828b11620a5c14a8293114a233446488d10dd219d433985951b7206dc06a85a90b4e03dc61f835106ce0bdc07ec8dd01060ea465a859081ef1b9444e889b1046281c44584e909ce258c37883ab187903563398a7d145222846a4884114dd031e21c81d2805b1b942d18c310e0d002633585ff169203f445c862901aa0a2c004400b853a22fc3848a9912ba1c2c18581090d5a27642d1873b0ede24d425c8065062a031c07b87d6801319ac468866f0ce217fc5a4802d01fa03542a188b91162260c0058009185e015c33589830a9e1b94502822f913a30fa084c7090d5a123a004c8b911620cc446885ef056600d4295800901fe02ec2a788bf1192042401585830b4631d465f4109917e22ec0ce837504820422004c0ff0012065c0d3c5830055042614b8295115203fc0be854f0bfe137446481a70052165c2c883a90c221c7c407873f091e051444e88a1109221045868492801703f445c85ff169219ac4c1854f066200b406a854309ba0adc15c8109006a14ac041822f0056160c005800900dd14ae17d81ad02b508be14b829505720adc45f88c9045e065c096806f04820ea438f88e9091f2a644ae88da806b00d40ad837c83df002c2c140d58bfe2d2401688d10cd6155c295802d0c9a36e407e88d10bfe2d24338866f119219ac06a85a70e1e227444d87bb10c20b0446485a709a613546dc88b911a206e458887230e761e6c2b38be51206123c31488bf028a35c206ac4d309aa17bc2ab8671119207bc2d4870f1136218433681b90e460352336c8c90b521c3c635889c83df155c6a38de509a619bc2f7896310fe18dc30384030fde1fcc3fe8b1d0e52110c0f789030e9a219a326c5ff169203f446885ef0cd61f8c44e8c3f1172150c314c7131511155e46485a309a22b6a295c53b0a8512e645f88b10e12257418586ad13b22afc39d430b9532305c38440fd8bfe00b44688b490ce219bc2f788c90cd60fec25c85a10b4616a42d386291162155c33687af0c9a14ac46d81f10fc617bc26a84d30616008c39388050ee6275406280fd10cd0c2e26984d50bde0c2c5aa82e503061f240038865100a2752295c7af126a1c842958c0716a919363d785ef0d5a1f8c59984d50c9919b645888d10f8e218c34782e50cda0c2c440468f9162232446881f103e6236c58e89350e4201941858bca8cdb0bb432d80bb087204c2326c8db11ba1c840c18b548c53))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87425b82ff14521bc42d3889313b228b2108c8c9118a36e446888cd01ee072c46a82750c86159438c8cf50506084409682ff04e109d64668643032909c62a18ccc843b190c67a86d704d2098c17a41cb8bea01ac321819502c616843028a7d04fa226c4308185039616142c186f70056067c0fe8aee83971c042a58335087211dc32d86d903d209a417e41858a7e16443808a8d0669058e321819502c603442c883bd0c3a0f4c24281d282c7190c2a381310b0a160c1de845b0baa00ac25182831809042e335800b00022344462810b001223340058001005a03dc46888c501fa29dc4588379038a36e446488d50bea061444d8c3f19ce2a6c1b387290e8e236c4028d51193a0c7c032888f11221ebc59987e310ca0ab458e816313a906162b286730cea24bc4458877193a354460c87211622205c0c281b3987e339c54d836711b506160dc889d1142281c4208a7f12c618fc208840f09de170c2e580630b522b1a07ec009119a002c000802d01ee36e446288c911a222e407e88e11136222c0c288d50aca0ce41ca40fd917207142fa88cd119219ac45f81b311c21ba444e889b11462ccc3f187c510c21ccc0e582ff060208a41828701116216142c181a100562bbc07e81e91645072e1b084d505ca0b9c0f8821d03e62c4439187a310d21dc4139867f0706008409f80c4836723542b285da830b19ac29d415b8e52237440288aa81ef23442ab88c4805b36e4005802d009f22a42a1804e80d7355c37d8583066900b601688b9115223442fa8db90002231400588c9036e01541a8836906ce01ac3958a3710fe134426a84d30b4e214c42d88db0e9623743d688610f821ff43ae89d503d2058c60588b119aa311c046406b805a22a431d88c30c6a002c02a836706d20d440db83790002231446888c90cd601ac458810b11aa159407b815b00ca0c7c493415b8ce619d46a88c190e861d1c39c87a90b4e339c009827515b6227441587910395042e2ab853a81ef018c2fa86730aca249c49b831f09aa134c6a881850e8e283c4a38ce680d70de445c88d10bea0004462800b00122334335829d064a01ac07b8cb5057a068c60582f70fd6056c53288d5021619cc264802b01c203446a485b481ef0b346a1406b91720c940008009119a262c15c80f714da268a02ac8a9036e36e44ed402d915236e400580548003002c00488cd005a01ac00088b91b7223540d98339116207460268d12836722a402ac361009f06dc4ed400586c2295a000c06b005a0024466800b119223446dc804f11aa19cc33a866b000222a402a830a800317d416d84dd0cd60ce432188b1062a00040ca803d0b2203a444e889b000a1f8a074c707187e16841a8854705ee15f46ae40058bea19cc33a888b10c22a846a887270f2e136c1da83b31485000645886730cea13743358853111621dc55080e91aa20004002878480ab17d446a863b0bb2215c3f084dd01d20004002805481d3215c44f87070b52339c61f885310c217d416d80e900e20ed432d40e98bea0b6c42988571116218444f8707187e339c2d085a900e2196c4ea8439100a074c01181d1154222c2038c24d0ea901562fa84db156e1e8440081b316ee28dc42985a90b4e218467088da809f17d446a88cd119219ac656889d1136281c43b85f709b2013c4548931115a230a027ccad1136222c466866b0672190c4588aa11aa21c6c0af80e9062a013c1d58271114a1874288807107da13ec1dc80548757233446183178a1e1912027c5550b46013c25e87cf114a2a74461431587ca1872138c5550b462a72074c029004a0f4a035c94b005b0024468800b005a01ac6dc88bf13a6228c39988a1113621843e2889d0f76229445f88cd119219ac2a180e9117222bc45484cf116223b462c89d7166e0c0413d8ca7165e011c0dc837f05ca195449880fd04e6230c23687a308661d1c2d384a081d3150c2fa88d5117e2334464866b07b222c459b8ca711e603f4454845f16460cd40f4870107d6298a035c02d11aa0024466800b1192234407488b107b222e445f8357028e127461f8305114201ac4208cc881d322fc464827101d2150c56040e9805a235400480e9117e23240a3866b062a0c5c236857f0b4636e46b8427191a2002401688bf1192051c3ed88410a8609c4664831484e3051c24e40e9917e0024005802d01d222c4239831504e103a623988d5117e233446483d911720d5c03580e901ea2e0a035c06b045203f2035c8bf06ae03f459c821d170100b645f800900162324468866b0cea19cc01686eb0ad61cfc3ab846700d509c645f88c9028e1174468406b917e137446888cd114a01ac45885f513a622743f1838b166100b646888bf00122334005866b005a229403588b1139a222449589d280d724c446188d1099e22a46dc863b0a86295a016c8d10ce619d445f8009119a137400588c90cd6051c016829d04e20c6c185806b06872664454430b9262230a035c6750ce61cfc3ab80110c7601ac3b3876110ae24ac1a14271917e119c464402d917e051c45880a71446217c49385a90b4e0d7402f873c80170024468802d001622941e288a904e203541d588bf06b60a7426e88bf1192051c37288cd07f622e41ec83c911aa19d442f831b0e7e1cec01187570616204c44e88a10eca2104035801109250eae00588a5005a) (ReplayFast.packedGroup 6 0x2c40548057057a32d40d181cd0a5502c6468866b0002001403080e711aa19d45a4854305b603f446282ff18fe132c09682010fce122c0588db9089a2b246668591052a15bc17e85471aa2257c3cb822d848207d2100c54311a20fa423c83e30a9616440bd884f035e18d46dc8a08825b31fc26581e905e202c423c854a816323442458db9087217d40588c3e815319ac000800500c2039c46a8b490a86234407e88c5025a15bc60c822d03d236e42fa8ac9187e184444d83a910c202a432d84390a9502a617980d10b22035c0cd8cb5019e2a1410088cb056e379c054802b098215dc2f1422d8a860bd41be82fb1b8209842c883a90c222b22096c66b0002001403080e71692038409682f506fa0bec6e08261039b03442c8802b089a132c1f1848a825b19ac000800500c2039c0f4806111aa150c45f88d101fa04b446240e18cd60004002806101ce23545a48543117e234407e88c501c2068c11f81e9025b36e42fa8ac9187e333414a8297113a226c18d882310c23544276865b0ff61c6c21e897e81cf15344c14061800a018446a8c6d0001038611682790259018607e88c509a2001416d800111a219ac36d86750ab6073445480e70e2e01846a8876d01c20ab40aa81b70b7a214c43f89630c760fe446184cd0dbe0dbc1428a16855b234407e8005118a1b6c33a81cd00c235443b680e71b72000433588d105b613442ad88a901c21c5c15681b70b7a3574429820710fe18ec461844b0d6e0cbe28984a681c304242de885280c3039c6dc80010e2e073445480fd118a156c46886750db61ba426880050cd603842fa832f0056132c03082ad0c6a1904084872b1186214c1458295125e22c402d8325114a081c67b8780855b132c46885f50e2e22a426886df0daa09fc655803b096612c4140836f118618ec3958a3b052a214c3c0892f00b62292030c4cb0e2e22a44628139029e055c452801900c20ab432083e908961b7c218827f096200ea197c0e10e2e23142688029050a1674138813902ae229403082ad0607133451942ad914a231421088c284e31c5c0928c7b19ea30cc01d86c1094a179a073c0fd118a234400282db1b72156c26880e6839b36e40e642118c861c5c143814f12ee31ea0e6c6db0c8603f4462855b09a2001416d800111a219ac0738717050e341c4bb8cf51aba081c13881550605039e33a88bf0a863334384831b113635443b685bc800b234407388d50ce619d463488b901fa23141b080050ab6084444e81cd06222384438895d1aa21ab42d68746800b001445c836111a231a456442759686132c3c04005800203f446285750dc222e41b080e711aa2d2463488d10cd636e415681d30a8e10e405d800504ea03846a88b1103e60bb4630865a84eb09d445c400588f2187431a8643000a22a213ac36104ea2342156c3610a8a156413ac02b07a622a447987b90f7a013442b88b1021229d2085c1091151039e08580010e2e31a445c80fd118a234433582ad119a2e2429b836109a21f8c44e86e70f9a19c4337827505da0b9407380bf0d321cea13ac7e3113a09d2156c0010e92042a13ac64f11c108462688b330fc617f4329865115ae1f2a0e6c7c7113a0732085c10b116222e445f835311a2084446a804d044f226c61f4211800219ac38882110a9a1be2108c8b9117e042c458830106a631a407e88c511a219ac26882110bea0d646aa867d0b661f8c43a88530f5601943e381bb0372287c172817d044e193c117866f0c0e239c39d862b08021d1a117c9971199084607e88c509a222e445f88d1115217d440d410b8002042c3e98b48839b0b9c17280bf017a193c0f8873b0e1e16ac3a3410b91722344335810b0685063e05d8546821722fc1a988af0f7608ba07ec18f039a042c000866b01fa31a410881a3033634e42868b5f158508464cc8a1b065a0cbc44340fd831e19ac08581cd01fa230c4cc88a90c7606dc468854303fb36e4480418f91a219ac000810b039a312c46a88bf1162029c14586750bfe0d6c61d8b31155603bc0b087bb093a23cc075818f0f1230620e6c10b000207f40e680270052325a0e6c1fd0cd6042c0e688d109fa210c02b83e111620a2c311861d07a605f431a88a90556246451d41fd8a1a00020e6c0010a1a042c00080fd0cd608441f68717118623446dc81cd04e222a431d81b71476216c42b87c1113e187c13a82ad005608fc0fe84f51c1622c414588f304fb0d4427841fd8e2e09f40a78ae9117207f4619803b0d8212942f042ad82aa162c13ec3a30bca0d444e842758e2e0a143698d39110e05542f542718e2e1b2c321828715fe006c67a826703c107361f687170c3207341438aff07a633d41348a90839b18640be871711a222a431d81b71476216c3ca81cd0dae33d413483a3073e05540ab895705ad073613681cc84232344000810b01fa17d41f689eb11aa2d0c4588d5d1172013444d88530f721c5c461866b10e2168451f80870a160fe44c38d2d09622bfc454410b800219ac08540fd800219ac07e810b98962d2207ec103000103de2a884d1126d00b64988643050e246c30e400b8a661ddc2e240099b1e0f942888d8f191e12142918e1b01fe066c0364001800223140058009119a2324468866b1b7200b407b80fd021622fc0e588d50e3219d433985650c860844120827d0dbe)) (q (ReplayFast.packedGroup 6 0x102c2ae89c6805f00bc45c40cf80ee1c441208ca10b42299a054c8c51392230a03bc061117e1a942fa854d0b1223142688a61042a153c325800500ee1f8c3e388630cae2bc42208c6d11720d5c05481f30b5a07c203bca610d361c441998a6111720a344c988b080c31a9432580050bea0cf445280771186033c2a7854d0b12163453088c509a227244668c6d117201846c3886318d21f8a067c711019e33b463440cf8e92230c46686370d4a192c00285f50482252c4628beb0e5a21cc4228575120a05fc06742419186233431b864b000a17d44a683c3194a2faa03bc0770c9600141208975067e2ec2120c2b111521c4462a870313d21d2445882ff117231144664077867a0ac400c88a9099a1c44352864b000a17d42a6858914c22e744df88c5050a1a6c65584d10dbe1d2431a88cd065e17741cf86b7048209a4131823f02fa244c422892b10a2241439a89f916ee195c57880770762360460688b8873f23343258005096210bc1e1899b10e50cbe26683a31b060cbc01d433d8e221a942fa839f12721b2c45483a91186247c2668a61067a0a1434d86350dbd0ea638885f5073e24e436588a912962314352863b067a1c0c34988cd13c60884458433d929623140ab854d067a13441668a0d11610e7e0ab858d1b410dc64198572847b1be437e823d03a60dc42a3438388aa074a07cc4c51106243410680f9065212ac5f485e683e322e446880050cb207c432b840b087e27141828b8f11b90df636d88c9119a23445ee89ec83bf151402a8b43050a1a1c36883a683bb07740ef86470035003e6b3800e86f7156c637434d8656238a0a6c0d106de220c2c840378a2a252451e82871a9e1acc51585b906da05342858781069a278401b86c103bd0dbe22b866085c30d9c35881bb17a5007e2f688d711aa0a2c2aa85a315c60b8400f831f153e31c444788890d621f8c49584d909ae2a6c46e88db11fa060c3a2879903f10b862d185ed06a6235c170888f113a0fdc54d82550e790b862f6835310920b8433c818b0c1d0b8614585ed0fc62b8c3a1873f05c21e7c58586b103f2060c0dc874e86a7321c46c89f085c3168c47c8707113a281c2f686370cee1f8c53f82e0868712640f8883885e705e420942f1840a38c44d0854110f90bbe53f862d0c5606ec21942ad96162eb4391425988aa166c12c427d954215ac51042798cc22ca4228802a82d705ac69e418f831e29a213bc70716b6170a130c28712ea1c4c13042718306200a133c1490b8d098619f8ab484bb00ac068854684b3015411dc4550aee074a100cc9700f6348a0fdc3270652325a0e6c45103a505ee351837a82d733cc323828704ce05d20afc9a105ed04960078c8102f607ec64b40fd8e46203a067c4d103a502a626883570e1e226c404839d0c01023e01480250b390186462889d1136208c56884e91162015c5fa8ad880ab15142ac802a804f1c5c4ac4005800219ac07e800500c2023c0548db900aa0c9401380e102d6033a070c5450ab2331405840cf914a009c38b812d019e133422586df04ba00ec2bb84ad03a5033e53b88a9036e1c5c46888c30c76370c42c885b0ed21e54592826d12ee0492013ca7711520c9446886350c82042c461885b036e1e54070815f004e00a40b588a50022073c0be82bd0106033c12c416b864a1c5c0ab82cd02c226841d0415f81c2234408588590ed2190438b8125050a09fc015812d02aa058401d4125918629dc45483250c0609c4452813902aa004401580a303460bba070c3250e2e15142ac802b050a068c3018e0b04ee020c6428c330baa1adc252813080ab023c000800500c202a438b8db911a219ac458828b00aa15142ac8d5d00560a1405886350c8622a40db827d120102c638b8ab30dbe26840564055916201840478001000a02a43a488d51b72234433a82db01fa2314335805506a2057c09288a50c421ec442b886501c2055408585f512a615d42a381d301622f1c4b183f90a16144c706823a8217190c08540e1825a1c5c0b080e10076357413f8977074a190c16b412d81ae15e42a341258e2e055c0b08125007615e409685e709963572092c1570e2e09fc6d0812482c313142bb85e682bf018402a836906ce0d44458808f00020014054874911aa1c5c468866b05fe0c7c6a88747091a03840ab8207007604b606b82f681c31c5c070803b0422053c073c2d70741038613f839f043a0b5a02ac001000a023c05480610e922354458828b1b72234433a80fd118a038407382ff063e1c244ed8d51113a1eec59982c300aa2294623808902c21c6a02ac7170d960152073c28b0e2e1d2446a867501c2188445281570a2a15d42f240e185b61ec43d5886512561a4438782c10b4202c42fa873481631b8426a84d303a610e432d8be502d23462054c08f00c20014000866b169215344f4408f811e150c468800501fa231400080a918da2352054c8b1051622fc33a8673014e03bc61d8b310f5e2ccc0b580651425023e0308543117e234400280fd118a000433580e716922354054854f0a8a156463f802b03460af46dc8057199a038418d86e51aa2023c4ed40a98cd60004002806101ce2d2446a8543117e234407e88c5015215d42a381d31b7230fc44e889b140e222c65d8d511622057c53f85910c6a0ef2054c66b0002001403080e71692) (ReplayFast.packedGroup 6 0x202442084e90ee22ed42808d8a809f36e44668b8911a201dc0008197007e231426a86e500ee232445f85431806013c660889d1136228445188490f762184420873315e2069c04c81cb1162275c62c827b03722c743ad87a5011a04fc08341cb89aa0a740e588b903da07cc2f98b1d1226184c406863707aa137c31e8bfe834f1b9445f88a5028e276c13d810703722c743d241979b722e240cb88b10cca300a0cbc077000223445c48db9119a22fc01f8c031982227444d88a90fc621846348af10662072c0f482fb01a2020c1528197034d072e19882cf1bea35b415b80790b0611220ddc80909d2362c5da417b806627643d48106825f160c0e640cf881200ea035cd5700d6161434e40778e22150c03b8683019e1be40bd854c819f1f4c458828b0c9600fc46288bf119a17b463688b9060204bc26887e30dce27045f989530cfa1f1c3da81bb1c120b9452380c1011a2ebc3ce875e80ef1c4446880771776234401f88c518da22e463481cb09a20d6444d80ce82f71f4c341871118da249437c81d914be05ec53041d98e2225141188c5e83971c442a68575047905ee11c8a4f0cce0e6c22c412f8e2215344a241298b56125c2994107870a331c1c040f3908e24bc40a81db1229037e2bc803a81b3163c2a340a1841a32ba01fc03f01421a4c49840a18646232406c88b1117e00fc06f8689132a028445c828d06020d5c079894311361f1417281e90cce198c52786bf062a18741f6845881e7036445888bf014222e4180828d064600fc06f86890afe2df452f81e307ca03cc45488bf06ae22bc02781058f721a8c3e28b7a81e71a2432183d3121e06542c7881d0a8e2da46b9860481430c8c01f80df0d12232406c88b1117e02841458d7b1152190c487861d033e0fb4531847e81bf036445888bf000a234406f88b9051a0d5c6dc8a350bea23b4584889d0fc602ec21c85310afe152a06fc8d1118603cc06c88b101be22fa079c323007e36e400288d10bea2324461869301e632b444d88610cae03644588643062a065401e8cad11461ccc44e87bb0f5e22fc2a18c59166e0a2c0dc8c27138503ce01f8db911a2036445888bf0396037e47f88a881370a3c4c4407b851a2c2c56b879b1a4a1cfa01fc07b0646036426e88c9007e026c28780d9116222fc03d88b906020d5c2bf84fb00ae037c2d083e681bf15fc54b83dd0a1e13ec09781d90a8e02ec6e580510b32032c476820302f501ee04d80d90646233446481d90a1e0cd403d80a10b461a0c0838701040a037c079889d1136228c3dd8733042a17b446485a30a1e22c445f85430516337c513827b19720c4c0dc88a90c6a2c2c08287a7171a2292079c70b06a226ea03dc09b0646232406c88bf171201ec2d1899d113a228c3d787bb0e66168c4688005116222fc2a18b370516337c5138c2709b236e40dc89c3161101ee28780d90afe01ec54b832f09f501ee28e82dd09f60cd403d82b0814315fc341870106820cd204dc0a10136137406c8323119200fe2d188bf11720d5c458830110f20d14367889d1136228c22387bb0d1a1ccc01f8069165e121a04dc0d90afe0ccc2d080a104b604a445f88b111720c04230809b113a22943d78a8b1471028606c80a104c62334079851101320c8c46488b1118622fc3418543197e0a2c44d82e908be0cd408382050bda18dc189cb05143222a40be8aee85d322fc4588cbf11461ccc145889d0f5e309c26e85ed05d1098e05080d90646137446188cd000a23445c488c904c6026445888bf0a8632fc145889d113e228c3d78733184e0ba41e8843b0976154c23a4263814203ce19188c901b222c446188a5117e051c2d18543197e0a2c223808b0136227445088a306261ebc3dd88410e662d9c0798385151e1d1a050c32301b215fc199857b0c0a098c2d086e9117e230c45888cd000a23445c488c9073e227445088490eca210405083711149028606c88b10afe28e457c807b07860ac430982ff066a062c22f80a086e313740a385c90752028c02b8adf09fe0dc41e1818b0c250ea620c841510e50e7e2a1870a84c715fc10582630d0611446ad43718b8a11ac1b843338666151c0e9851101022d4427f4345917e0e242fd87aa868311442a5814d829a035c6a7433f96a2199a19ec57506672d740e9432f81020b9a191c50d075d04be09784fa85cf152c58b8546856325d438042a592ea260a097c425025e13da0cbc2bd032e0af40ce882c83c70d1427f415d929e00aa06cc0d903c622fc5f688c9054a01f46ca854f0afe298c37b8d75197e168c454889d11361eec404815d115e22e20aec20502ba140c05d86691a890a962a180d917da232434188bf114a051c152854f0b7e15fa152c9831b5a1c0463488b905fe2ce43eb87d50f8a24ac1738cbf017611442a540d98fa6232406c857f117e32fc44e884914c60d042e98b89000a23341528d8f0786184c0be8cd8854b22fc46480d90afe32fc45088410b46153c50888a481b322fc2e988c906b6234461f8d6511461ccc44e8849000a23444668d95114a051c1c082ff0e020a944ba86cd01b201fc19184ff11860f0c31b887284c7353c6a2424182ae146c69d4069808601a2083c02b14c613ec083870083e31d2c46e8afb0fe22ddc319863b080505fe46284d10c9600143f087e31a12219441783650cb2))) (q (q (ReplayFast.packedGroup 6 0x60c429889b054e308c3d789ce82db15b464840ef8bda205439a87e310a6226c422888901de308c626880a82730c7c2b78065124d005600087170a26133420685ed11aa05b426884d509a615d453389ab0bd2153c45281391922018c390873f0e6e1fbc3918b3f0ec6214c05182d5002905b600085ed11aa205439a87b910a6226c4228c2319a23134390811f11b504ae18f856f025613a20b5c67902c70c740c588c0829b25c42d74145863e15bc0328bca825720a441187b5111e0abc30586f2822f008c39d88130e3612fc1e383fd083503060688aa7029902e62ba8513099a299c2f185470e2e2a8a056c513099a299c2f5812b19ed01ce00088d50a86239445f4061865202e2000c061000100fe4d0803b029e0e82000c0ad007e00043f58144807f00041158b8911a2233446288c900e622a40a28117007e154426885a318d222e401787e30fc21ab4355882f073a2dfc4e385330a6a110406080bf11ba061c0d88172807f00042c98713007d05160568073028a37620a8c15111a105160b180010e261a4c0a24163800208ac46688d1118a22c40398221115105466dc85f502fd0516544800081ef305441740ad92960002039c0010e260a1c07b80730d26190c4d28c63015a05140b58162828b00043898693117a12045dd40ad80021c4c32189a50d2602b457f40f786760002039c001129601cc07b80010e2609840b58061000a234446488c5119a0004130871311862fac31b8873109a1cc447a853681ef01840a2815102c61a6c00082870c8e1c4c4bc893901ee091c37e41698516018c49787ad0c420aac58f82250c122c4412f873a82c7000414386470e2625e449c8d3d19ea1c0c6558269178103de0a2815100c203da0a8c001050e191c38989791525051603981451712233445888c3118a2fac00288d1114a36e431b88730e3a018c5258845109a135426983ff10a22414398887f0cb2195c59a816908ca296a0a2c0731712233445888c3118a001445286371a6d01ce115800080c301cc03040ad80020a1c389823719ea318c13484cb127202b456540618002018446840f7916223145c488c9114a0a2c07b412f80c60a2c3f286e7126e1cc43b487b50ac6159c2758c4703161edc58d89e4822f000438985370d3625d412389b0817326841d14079859a054403c80b881af0bc422a859a810b181404240c389a2154460840858706151c06b803a80ef074c2a383bf1c5901ce5678000808f287432c4041837207e43ba403f9aca0cc44a089751c3603fc2954001808201dc01f8001117e232446288b10b46154465f84d1051620842238a271136282c0b688090a662ed41db8047022e1c943af808c80030004042804100ee00fc14e8991117e232446285431152168c2a88cbf09a2227444d88a10f7620244208533018610e46008d4f115e01ca042c04100ee00fc09780851192231446685a309a229ea097c8bf1192231446688b10b4613442f68a26810b010403b803f053a22fc46488c50a8622e42d1855109a232fc198889b114220244208535018602ec4ad81ad06ea01ce086889d0f76208c44d84d10a2e13a40c2804315b9010600080410d0601dc01f814500e622c445f88b9060207243218195106a243c30e8a6d02fa067c1ef83d3148e163c3d5817b12563082039c683122e0214320885d08a238346d68b2102c50106466803f118a22fc000864b0a860104458828b025e051445c83010e1601cc44e889b11461ebc3e287330bda287c5958c2714d230d42e7414580021a0c0d380010d0605340a281bb1bae257a0ddc33505f208140b18700825f0104458828b0a86233401f88c500ee232445f80010b42169c2d4812f0bda051445c8779060206ec3e387d9113a0b941bf8a35049e085c1248c1e828b1a0c0a683350ae205ea097c5a1025d01060008041117223342f68c690a8600fc4628077119222fc32581450e16292444e889b1142228c26984d50f761f14420873315d228fc13d8c5703721c8c3b8879b13e62d5c17181f6828b000402088b9119a17b4634829d0a8600fc4628077119222fc341864b0b42169c2d4812f1b5a153c2c2802b042a06ec3e387d9107e22740a281c70d6228d20e3c5ed0e8e236c3a9876f0f321cec1ea86c909aa351c0628ae905da1ee45d78847125e184c5a281c7199106ee3dd87e31a8e2ba20d3c583068105ee097854702c716140154145828a0c141c0404f8b4e16a40bd40418d060534198898305f616142c18cdc800301dc01f8001118a232402784d10aa2168c46888bf0a861c2c4ee889d11362284411880910c20e6442084e9176a0e7429985011b7201041d6843f088217d432c871f03d6236a035c56308d1013e45f804f0d2617fc03b8197113a1ebc03588b918d2058c4588b8b06020a9c0be822e82c7065c44e806b1172013c3dd88bf0d26266409fc8af115101ae0278197113a1eec3d788bf027e22c466f806b036e22a209fc04f11a2065c44e8a07021622844208077119222fc349898302c6153c45281ef14220b642d0813e832f36e4601418589a224bc0dd41638d26260c2c285830056068c6d28c2e80d701ac34981630c8606543028185035a0bfc37b8a1f05ce2bca09fc69302c5013e0278b89007e01dc46488c5119a154426885a3117e150c3858a49113a226c4508823150e) (ReplayFast.packedGroup 6 0x62426e85ed0c6e18e446188a902ea00c400288d11b72044c47c82db0112223c4488889109221944958af11216339c53e8c3f08de16a4309818b022d022616d818917ae321c550874300461c843cf87f30366227444d8a0710c22bc44858be512c6125c1d88402806322942f688b10312192c018811305b6039454188f91af2223c35786b10c4e1ee444d87af0516047c162874b11b60224156879903061d3c153821b03f1044e45881891172023e02687b903a2189c574405f92ce0622018c64b0c6e0624303805f11720394018888f11121ebc4958c41022500c62d181890aaa017c33b86790bda2a840cf808f0226226c450884102fe00c414580410fc505fe0c48b9b19d1044e0cf85a30aaa19dc33c8ce704aa2e6c0bf88db10762592047c83f113a339c12a811280bf013402f889b033e339c60483611966236a00fc8cd003e004a000c001011d00260008008806f000401b41cb8002148a0e4c0010b39014e0008052838f000426341bd8002279a0ddc0010bb506c60008c70835700041a541a9800206a20d3c0010e31062600088d4823300042cf404b80020d1a00fc001119222c446a85ed003e00144688db904120744025888f112222244248a0710ca24ac43d860f12162bc466882710e0d012e47c82090bda321c5208aa10a9e1d0c390879f004216842d385a903a6236c21c8b091216094423e8862804329f451b889b17ca2a0200fc0010bda232445888d509ba192c02c80e50b46012c6bc8a8311f220f444d888f0d5e1ac438588490042183c3068183003e000446a8a8311121f7c23183cb15fa29cc26c811911b9012e00088c90c96235433b804b111e22244498a0712562104668801f9536007c00088d5092a33a20bfc92b033e1af2025c00111aa19dc33c88c90aaa0b6c3258aa10de2067c00f87270ee61cfc2d185ed009620f4429889b18463344089c70b1736044c46d404b8fd217b4423804b0bee20541eb8cbd1615012e40487ad108e012c150829f09523232072c1890182268428c817e80b300042f688b111aa22e4146804d061a214c44d8c2319a230243a5803311b61d5c3cf8059034e1bbc61b88c1111e22245d787e30f860fc4072838a834f0c341468679033e2a842b58889124e25f43e180e50545016600088d5116222e4186805f033e1bbc61b88c1111e01640c5884915c9067e33c8bf680bf0c34146856b00be249a0cbc6db1116218454f8d6b09e6195c2af873f0882149c04d881482e71c5c0b941458e2e05120c4c1870182357417b41758a1e0a1c00b82d119e62e8c0ba4041851617b439f874316161e7c0c18040830f15f43428340830b030417b81ad134218140bfc455026105d60ba81bd161d05ee302813082e7375461984cb0416357417a416b8cf21bbc112860e82d31434553858b02aa0ca406d8d26829b1c5c36582411ab90516286851f0aea2e1c6328076827b1c5c0568d691a0d04be32480658e2e353c36a86d7098a0192095c717025504860568d390b0e1a1c14281210da231ec6a7412b815a35a4090c4cd1a0202b2079c0f30da9047633188370dae095c14440a5814a084a08bc18300e103ce5b4866081df32bc01d40db8e2e358c67b40d591c2196410d8320811b0554030406584fe00ea010c31d03162f7a00ac18311b9004e0098001117e005446488d5116223142b289cd111224ac02981968027000400a88c9118a004c46188d50aca22c4466863719260a2c36e84d509a601940104013918a0054000840d06f2235446485651162233400988a90c8e0a1c04688a5002e33cc1688175123a0bcc0de86b902fa06ac49682f51171023600088d5051604e446685ed11921594031812f124e1354269831d004205a43dc883d1136304c59d8d4705820d9c46e8b4512662c7a010c00111aa23242b2828b124e0c741868139119a17b46ee82e1011a03bc39d864b03062c7c0dc879717aa1ec2009c5ed0aca35640c486391bba008409c80db0e7e1c843c7883d10a6226c39c87a5101a2d1c59d82450926236c09e801280431b94147829100422ffc522408d800223544648565119a00144688b8906fa109c67f84d50f6d005646688c5116200544618beb0516000431b85ed11aa170406a84d509a6023407981830e46045c0c580ef0ada1cfa08bc31f0ade209a079c3091229023600085c111aa035426984d50c6e13845ed806580c6019433c86770e42239c3ad8b3f03721ee466a82c1023a023206ac6370bda03cc36e81450e6a25345d387f510a615b4422867900ba32a448a8183022d005600088cd0bda231445888d501aa005433c831d03160a9c3d887ab0f5e23dc39a888f0c26137c379401581aa23344628015000218e445485ed118a22c446a812b09a2048445f8b31000222fc26888d50b8213844e6888f1112150c3dd892b023e09ec60d4121800215d446a87171a0e29c44d58a670cd61a8c452854f00aa018c37688d30d0e277c447889111a21ebc4328a2512162bc458f8121093201c2095c001118a22c446a873511121eac09580a70dde181c153412b8e2e341c335837b19fe15d42a78a6680430a3c3728021193a15bc032812b0299005646680d5002903be26a8b1117fe1cec277884b1899005600088b111aa05ac00088d50bda05b44588139002a22fc05380ef09aa134c39f8723167e)) (q (ReplayFast.packedGroup 6 0x2c29980f70291007e060801f0652357413c84510d6a05ea00fc059003e09fc302404f802a062446488c50aca013c45f805300bb00146dc854311a5013e46288c9031215944588013009e017446880051b7217d44f688d311f2223c448888910ca24ac32c865719ce29f412684390b4216a446d813103a60a2c3fe80d103522ccc015845f0885017614388c90312159432186810516017402f889d1136208c573800280bf168c2b2870704ee1a8c2dd883c80bb1a0402c82ff1aba25f41a0817d090a189202cc0c1003e142428c86050386268435a826a809f23240c485651162004c32188b9072a0a34186804d125a223c4488927113605f4432805d1812339c4c788d11b7217d46568c3f16660d8c0ad40498c96316c23684710b86139c2d084d1003d010e06089210cc6198413c836f0416115419480ee803f0304098845502bd0056009818911620054454801f006322fc011c1b71875007e00988b1002a2e2c45c88a9119222c40c48013009e230c31d802311a200146dc85f50062227444d8a07111621846e184f3003e092c32c40319192062445884dd00e1008e4548013009e230c31d8379116206242ff864b01ca168c2aa828b0046227444d88a1153a1eec503888b101235e442088f315420fdc475836906ce316c370846d1952099a011c6810e0e016438540159192005445f80231172069c45f8189062e00c40028db91872237a018c6430d02111418a83ed0061008e0c4804d1136010a00ac05f05b623240c484dd062e005414588d1000a36e42fa88f900e2227444d87bb0fc6222c4308aa118a213cc00f86590cae008c3cb83b517ca1e0c02482c480e323e42fa828b19ce2a6c61f808906ce1d0400f888f11221ebc3f1886516b219640388219063a0a9a00fcaa118a2007a02fc8c91172062402f8db903a1017e3218681088a065418a83ed00be0f4c2d085a30b020362034c581005501663c983510d462ca419581a5110e0ca417b404f8c821392018c6430d0203cc1e981951a9e033403a8094805b14444218aa8802b0a1c3218681088a00540ca831507da070c6ae83d3019a01b417b801b0722079200fc4f30e750056340802c8027005445888cd03120a2c00988bf0a8630ec55586270c0e2a543844013831222c400a808f1172007c00988cd0c6e230c31c88a90bda1c5c5388d070d4604f44688031032e226c3838c3f0b420d440238d14808b2ca45524015831223344588015014e007c00988bf0312150c039828b05c230ec5988223155606e4022818b009e135c585871b0f4e09cc5b087d711161bbc54f86770e75013e286851f1b25011e119832705e9010617c808117f100e601c86b3186500c60a28012802b005400988b1003e23340c4800502c62e2426e88b10b8206244688a311136214c00281451b7230fc43f8c2313f2334453e85ad178a1d2c3cc828b06c229fc5f28b0b008d00560278013003e22c40a288cd006206240b185ed05160b8402086ed19fe223c44484d909ae21243dd8a071256183c08f8c230029010645c864b0312153c2af856100b2010445240318c9600c40c440598e2e09045c38d5d01b500c62f6828d009a0c346718853113623044478889184633440c5818310921f8c3e180310a7a01ea027c013003e062446681450cee19e4335864b116213742f6804f02260a2c1708059111e22243d787bb140e1f8c4958c2309b2135c08f874711ba1cec0c18c410b61016638b812105b6192c4668189153e1bc417f80db008222940a68b8719fa192414280b080831cec170828b0bda01a402087b910a60162089c8b1031222e41ca828d125a223c44481830fc61f0c03dc4d700f5013e46685ed031219dc33c864b06f21bac2b0819f0e76013c45c828b05c2126c454814d114a01a402085250f72226c4c28c1311b501a637387e1102a1f0442b80599136304c6118746809f17b402688531136308c66883611886236a018c28d19fe2c2c576879b1bd5007e018801f034e23340098189014e22fc46488b109ba18e4027889d1136228c3d7888b0e662f5c6438aa10dde016439386070f4a1d6415382af19ae0a44583404f917e232454c8ce70c7218dc2f686350312029c45884dd0086013c46f888f109201a44688db9195a30fc484890706ba11bc46d86130f32062c0c181f480d322c446488bf008622e4454839f0b42168c0c380c10a8e1604553802b17ce0a0c1a8897b0dad013e02188b90312001430381130b42168c06085470a9e33ba018c01f034e00c4464404395320624146804d146a0d5c23087b90fae127c5c280fb00862b32018c189014e22fc45888cd0026137401882db009e00144688db9038e237c46082091212241c44788890306281c4958cd1100629f2027c189014e22fc45884dd009e227444d88a30f5e1eec445873317ae321c55087270eb2150c1c48ac100d1013e45f818919ce2a640278be111be230444788950316281c3998cd10e8e1e8c139854316c1013e45f81890cf219dc08985a10b46061c06085470a9e16044e6802b111e22545f38a070e660d446688073009d044e33b86790cd62a6467388f10e0e14e44ec88db0d461cec02c827d112a12dc399838680b32f5c6438aa10e4100c645881891172016435281d0803f23340098031003d022660b8aaf0e8d00c631a88c91162) (ReplayFast.packedGroup 6 0x2c1438b6b059614340b78c9f131a132c2c3844f056a053c4d48dd5192a0772020c57d177d00de2aa82b2805b0a7400540238aca232200fc55f0ac21cec56b87971bd5004e2ba8055039a0972005c01f0016004c458802d117e062401180431189008e0c4850d0046364c45485870b160f4a018c99f0e0d00b6005871711620624025801f0b82004c01388c3005a23142ad8031114a018c614881f104a20a442887df0e5e1fdc3b580410d021fe401b8cf7021a053c108836d00be179c45480010c76004404f8087026e02ec0648bb5137200ac2d584390502018464183f90782034a020c1891852207c48284d111a200146dc85f513ee1cd432b831d063e0a3c21540378fbe134438b81890d02005401b8d4f0c86123407c8661115210e422988ef137200f4087828b162500c6145803106b2234434087f904ca0db402c403190a61ee401388c3051600c445488f30c7628ec1a888d100b21a043fc8264805b004c005801f0096009c38b88b10312143402b81fb00ca23440028db90082153c2c58d39005a2604142807510a6042a03ac2150bea222c3d688610de62bc432b831f03d210ec220823f0e7e026c0be861916060aaa020c50d03f6015c38b8bf9135213dc01d89a107da09fc5e6808d04de0102032c50d0d02353c0328cdb1a46325c1a7807480cb353c5944061883a00440da82530c61017e1b6814f0e2e132c6ae80e680b316e40a787170a2a024c3c085e5026e132c07f81c880af16e40a787170a1a34ec2f28cf118f500de6a787170076268413f808d130205ca013c04f0c821c5c01b802700ae00644da804d1aba0e5c3824057806e144c0818641099a1c5c21a8bc3080e072401d827f0119013638b89ab02ae081c67b4027806e144c0818717004e0a1c53881c902aa129c046404b803e062445888b9051a013418687b90fae226c02588bf146a0d5c55586b106fe087c6c887a3115e09ca025c8b91162012c00f800b0026053c38b8189009a1ee414685b900ae018428a8781012601942f284cb050e02cc0e440578b72053c38b850d1a7617942c58ae107a622a2027c14f0e2e13342dc82be8097007c00585c10026062445888b9051a013418687d71136013c02588bf00b20d5c2308c67146a231407d8aab1b0a0dfc10f8db900ae05f4075826d04921cec3408d23047e157c0f488fa809f004c005801f1162062402687b9061a0a3402788c50ab60194321805e80cb2b844544061918a06243e888a4809f002c38b8013003e22c403088c30312013444d8853061a0a34027854f005a18d432188a900ca23440028db90bea1aa42e889f90a5a1bcc1fe870f111e0d943f184d903e101962c589811a721c5c6a78bb3098a2f42027c50d03120c341468bf909ee2d7c4d4805707da1164154804f0f621eac3d788d1000a36e4432888f0bea064432b85270de501860c4830d051a17043208103118a156c02c805f802a23440028db902a217d4296402d8a1a34e4142858b1302005436f86d7156633d401685df192a09a400d83a5046a078416b402d9a7200b40cc83150dbe2acc25e85cd130e142a027c03b0d021dea021c4d1044500de28984cd0e2e31742f0815519ee260413f830280631c5c0138d5d0d95007e0c4801f014e22fc458803700161704009857500ca23440028db90bea237c03888910fae226c43281150e121c1c32b835d00c1007e01888b1006e002c00980431b72007c4548043000a234446285750092017c46188a50c76340c03185f5125e1eb44308af10cae07a421c81d30a9e156402a84e91302233c372804e80e718ec2fa8d0300e3222c43086ed0cae153c06340658d0203042ba85470a9e156402a8279040a1a8c63c82fd05fe0d44666818880871a0412c89a10086353c096854501ae015200fc0270c86007c6ae85591302038202fc5750e2e055c3c085150bca132c26280551aba26845db40378062002c2e088b1118a22e402c8189116222e4026889b10a61ee4186828d118a1704009803711a200146dc85f506c21c3c02f88a500c60aa43d887ab10ca1f0c32c8657165a0d0a030c4991071017e2ba871702ae14542f2805511e62ba40858285115206bc1688b9e806f23142ba8013116222e402488c30312013442987b90ec60c3414685ff0c961a041b08037114a018c15487ab0f661ebc3e18731111e382420f80bb03d2151c331854f00aa1a8c5e584ef0de6085437084d3079e316c33d80e310d2028c169841714fd00de00986810e2e23cc454864319160b4401b40598312013444d87d7061a0a3445f81390f160d5c51a811507022574358814a809f05f450740498e2e15d453380490ab22602024c7170aea299c181828500a900c600580130a3e040c2868bf90aea013c01881d3009208041df8199014a142a027c51f0a1a15d403b40499302040469340318a3e14342ba848300ed007e14380270e2e357410e898102aa058403040158d020192005c013002a013c5c58189116222a401888c5119206242b288a9001623440028db90bea27b4469888f112222244118a0710ca24ac5a98af119ce29f412685a903e20a2c599400b919206242b288b90bfe002c44e889b1142208c44585a5108227b437882ff063a0122005c8b90d020de446481890aca339c1458a9b0272007c26885a30e0e095435186610872)))) (q (q (q (ReplayFast.packedGroup 6 0x25c02a80cc806b037c38b8d07006a299a020c02d001e22e46348041115206dc466863906c2018c0fe88d080c7233431c83610e2e17b402c88a511e61ef442b89f50d46018c4618beb01b9018e38b84cd015a33e402a4041831201046dc800511a2037c634802d118a003c46685ed011215d403188c317d6006c31b8a4b024e253443d83ff07fa13544228851120a21fc53f8657035e1c8c04b87ff00aa110c261865c80c715d438b8a7114ce15140254041805a003c38b80df030a02242ba8547039a020c6e5810b01dd00d609c8054805b0514007c1891192010400788c50aca00b444d888b019635aa016c0e70196062446880051b7235ac61f889106a2219417a81e915e1003e02088c906f2233400788a90c7201a44688a3b140e22740c488cd111e321c43185ed11a200146dc8d6b037a15ac016400f8082039c06f815f02a204f4077857d030e05e400780350156034c0594041919223342f688b918d201044628067081a018c4548639036e035444e889b140e1f8c44589f50c5e134c03286af0fd9019e0c488c50aca0d8446685ed11862fac31b8c9311ae0d4c36e830f05c219e426a83110e421cfc46d8757153622744508823108213bc5d4806680c7232446288cd0bda103405788a50262052444e889b0f761f8c445806500c62c420a4c3611812339c38486b10c4e1d1c37a8065831223346438064826306242b288cd0bda0b840b680d5113a226c4508a070fc6222c420806517522c445b9874681ab062446685ed02da0b841b08c0919ce1c2c3a387290fe601944478a070fc6351c5a6896e80cb06244668b9715761cea020cc691172232402088a90312233431c82e1036e0d8447989db0f721eec3578847111622745b78c871732302439e40418312071426e88b906c223342f68041118618dc03288d1000a36e461f88d301aa226a032c0df027a1a140324041808204f2060c0ff00560b640ad40b38afa11340e940858d021fe40bd80c1002602cc0428605026211ec07f40b78a1a050c05b40e381c6190c0c58a2f130201fc08940c78a1a050c0a480c701ca02da009c01301d605a201cc717026e039c06f803882d303042b8801282cb057c09e858702f10536594812f02de01fc553412f9652060c66d89a102de01fc022412181720cf2034c187018203fc0d682fb010a0814034405782d2015a050c0e7029a0db4050405780ae04bc38b812081ef05e40b9802b040a0cfa01cc0f7050e00fc0aa8aa7007104de1b5820b02b9035644586ef01ea211c307816b0a7a04dc3938b5902ca2052069c0f90a32268203cc0d3001101be641806e801701e4005402d805a03520c5c999001506160ef800a83070d34005400f801e002a0bfcd9500150026004800a815702ac005417b9322002a0bcc94f001505d664f800a824f049c00541738c2a002a0b7c6bb0015058e01688b282c32dac005415f9ade002a0aecc0b0015056e44b800a82b30ce40054153900e002a0a8c2eb00150536667800a8297075c00541498d3e002a037c06f0015050e640800a827b0dcc00540af815e002a09cc42d00150246048800a826f00b459e41359742002a099c6ff001504b63be800a824b0fd4005411f82a6002a08ec02d0641025e04b800a82330564005411793de002a08ace410015044e708800a821f286c005410b9686002a081cd8f001504060168d4881ff31fc00540fd94ba002a07dc88d001503e63a8800a81ef24fc005407f80fe002a03ec07d001503ce471800a81e300b40c640ef8572002a033c02d00cd03ae196800a81cf0c9400540e58346002a071c1a1001503860c9800a81bf0b2c00540d9859e002a06bc2cd001502ce0d380c10ff202cc63c86050cbe04c2069c00b0a2a01f46c7820107da1412036c00b0c822d2c0eb81bf01a629b405283f51a9e00ac064806c81a7002c34087f903ae2eaa066c57503a5032e00583250309031e0a1800a816f143464b40b38cc2198c08e845108aa303c6cf40b189f2002a053c57701bd012e0058b4302de27bc6e482691a99010e0058089050e1c5c2868c810096010c0ee8dc912d2053c69d83728113002c28a8157129228f4044813506ee2d0c2658d2b1771022600582751479009600588a7004a0222052c64114f1028e2b08d98803f15842af873b169e007a028c00b06de19842288663013e00ac0d5820300a20af204fc36f019604cc2c740838016151c0e98083019611440ea409b852629645e782c2812b0d54651408f8aea1704703887912ba1a8c358836f0cc6198441c845108aa043401d8d6103fe015406c802a811b002c0ab82cd0a2a02da03bc00b002a00ac0d18b2107de321470540158c82013c00a40298016066c65a8e1b0106151a006c68b00520034290811900ed00a6005868b011a0fa43f38028811b002c015811903ae2c842a38423085238b2014c0290d16114469a400d801600a4228877b1a6a181400687e7136e074a044c00b168600ac0d18081856e002a03dc00b0a1a320464b8029066e068c38b8981050a31cc11f81791c1604941f08cf7122213d44d48d4d042500de016803680eb002c16685111a390196005857d08a2109440e82ba80c706e45744061805a30ac0788c2880bf06042eb80fd0921016600585750e2e055c166851503be1792025c00b033a064c69c815c8087) (ReplayFast.packedGroup 6 0xd7c6cb85a911a603d401085691a3d003e0c48db9000a234446685ed006a35ac007888f1122169c424886511b621ec32b87fd12fd00d60c4856b0ad21d0c390879f11b6169c01040178312000445f8003114a23240a380170aaa16fa00bc1c5000222fc00188a51192051c00388cd0bda150c00b801b80d2014a00bc18911a200146dc849d187e234c07a83191136228c2b4874310c21ccc3d48659070a090c08340038312001c00088bf119a006c00188a90c72373c4918017118a00d466086a31b721abc0c4855b09a217b40b680390b5a1d2c46d8721197600ee543888e807306244ce85bb113500d600d801f800e000446685ed0a86004a00bc8a9117e233403e817f1aee161c07581350226330463b8c791b71000e0c4801b0132001c00088bf119a17b40e28153118a150c009801f0b5a16ac01a80170006089c46840358312231446685ed11862fac31b82e10e96236c3c4803512e6326a01ac1890cf2067c65d831b111e16d4424829501e2245200bc0d902a614542668647189e005c08f843701221014553834900de02d200fc189118a0264698899c802706242ba801311a200146dc8c3f00e2226a00dc189000e000445f88cd1192006c2aa85a3001e014c03e817f020602c424280ff0396141c089401b800e000445f88cd003622a400f80531561007e45480691561006e0c488c9000222fc2a180b1118a014c2b280051b72234a003c189003622a400088bf003e22944668923000e170445c8357060e22bc5ca87b90f76222c3e287d9113a255453480950a52306a00fc01b000e170445c8001119a02640c488bf1152248c1ab8307115e33043dc87bb0d5e1f143ec8c1d14d1006e0c48001003e22fc45c8019119a006c4528039000e17041ab83070aea00d401d88c30c6e0b8401f854f0376217c357813b107100fe0c48575117e22e400c8357060e151c05d861714d219ac3e2889b011d00ee26680b90c8e153c02a81bb0d0e0a0c50040398312231445f88b9060e17b42da855b09a230ac14d82990376341444786af0d6216b44118c2d11b9007e0c4801b118a001c2e08001117e22e400c8307119a17b428a8c690b6a15d400f88c30c6e0b8401a80390a9e06ec4aa86af111220e43e1811b14d100e60c485750a2a22e445f823b019a151c1df84570176142c25e8617012603843358d4f00a100d60c488bf11720c1c43c8d051136153c3e2818e803f13343238c4f002e10dc1dd83491366074a00dc1890036000445f88b90032001c0a988a50c960d5c18388cd0bda14340a18aa718d2007c461863705c200d429785ad0b56236c0cf85610282217a01ac8cd0c6e22fc45c83570bda21e45698831113a136426b87bb0135007e0c48c69117e22e41ab8307099a191c0b3821505061b6435181bb1c0e276c44d81b90f8a17dc00f401b800e054c28f850d0241001e0c48001117e22e400c8357060e23342f688c900a6001c45486391b9e248c00d88a516da15240a387d90fae217c424888b0a7a34a200dc8b9031222a40bf88af0a9e083a00cc189000a36e46864007919223340588189114a22fc45c835718d22db469f81e70fb21f5423986790ad61eec495872104f6123a000c189000e010446284d10ab6233400d80350072000400c8005015100660c48beb11862314268855b119a22a431c85c10bda006445280a90086294c5808677052e012c412401981ce036c09b871701ae1e04262803e8003062446284d1119a22a431c80e705b617b4266804f009a144c00c800111a200146dc8a3b0e56214c14a884710c22dbc43d865907860f342178611080e1e6c116803a8003144c02784cd01ce1c5c09b80db015a00ec2f48001080e05540158485157901064668007003600d401c8189119a22a431c80e70e2e17b402b850d11a200146dc8a3b10a6211c430878710f619640be83c303d2020427b8d39119e011c4d0838f098a2ae201cc18901ce1c5c01c81170d9605d4002815513420104462855b09a202a42db80df0e2e341c1ed8a671a5e03f2020c50d02c900d602088a9000e00d446284d1117223342f68361036e21d2025c7f700bd010600380350036062446284d10ab61c5c4668c69008216840218a711a0e299c244804a8087231436e88c28083062426888cd0bda31a43f1882f0ab622e40178bb50d461abc35880bd017e29c446d88c3033e295201ac01b02c2229445c8717119a17b42868c6902860d8401a88a90c7206dc47987bd0e5e215c51d89f511a21a8c553812b11861924592826d0dad00d606f8042803706240038379119a23242aa85a3001e006c16d80e7006a2314061881f111227b4643867900c100d646485a3119a17b401a88a90c72018c3518041025d018e42a8706808306242d1866b154e1a1c6bc807f11361e4c0b7403581ce057c0a68d4f06da03cc09180f8805b208c01b401b831222e446680071192168c569836110e2136426b889d11361eec4458c8717322aec39d871b03722962007c18911a236e45124007831223342f6800f005a2314020801311a200146dc801b115218e451d885310ae211c4308c35113e1e1c43d86570cb206041e681e9000e05744028351135e1c3a00dc0131b72001446880e70e2e037c36583f3014e062446685ed006a230c5f5801b0c6e21ec4228851120a21fc32b81af0872)) (q (ReplayFast.packedGroup 5 0x2400388bf146a22743dd8019117e00040bd813e801336e400388bf000205ec35188b90006002428680b7028603940d5810e8013062446480090b46152445240079172000403d807518d2232400388a4801b069c44c400383120004001800d010a23440028db90bea003c462854311a6004c011400f8002000c00680851b72234407188a918062274503800f1475003600188bf117200640c48003117e22e41ab830700021a040bd88a918d222bc0db810513b5000e0c4800300020564454800d01ce032c46880051b7217d400b88c90aea012403988c2802f0624462856513da234c448835110ca35f2006c0030002056445488b9001a23440028db9002e232402488c30c7638ba00bc1890bea23142b289ed11a6224444488651256196467381f305be2dc458e8cfe801b22e40008159115231a40db836113b60004340800302b222a435186af0d62198c330836f03d21154228800d0aea016403b8559013e151a006c189021622e41b08c69118a0de44648565002e229447987b90f7e1eec44587c51082058c5cc82ed175216843a0800d0ee600a401e80c4802f035c01240038002051403a88c900062292007c1090c76139446140078002056445481b706f20d8452c89db0f7a1eec6dc86af0d621cbc44e8681181224c401988c30f5218ec0bb4003831200040ac88a90006032c46880051b7217d400388d30dda0d44448815d10ca343a003c1890bea0b6c1bc856b0ad2001c44d888b10c21bbc32c821b0239001e0c48a7d01d21684068807313020c2a001c1890002056445481b706f222e4634836114b2276c3dc87bd0f7636e435786b111161f14397889d0d022dd46048931096a230c31d8b248003062400088bf119a17b400188a5002e007c45486391b9e248c00388c509a2156c0b6800f06b606dc01087210e76236c6c8808b058d003e5de86af113a226c5038809025218aa003c8cd000222fc00f88a9001e001c66086a31b722ca400d401f8312005c0078003000e000445f88cd0bda007c2a1802b11a200146dc8c3f11a62c2444e889b0ac2149c3f1888b07320a5c66989c28057046400d401f8312229445f88cd0bda2314268855b0a86007c2d685ab004200ac35888d30e1219e433b889d150e1cfa015c1890ab60084268874b11b6067c01d8c9a804331240c4401f8312156c268899d1a22227444d867910461f8c4458c35052a32ec5ff8b008037143469c814309ee2a9c0158479190603da00bc01f001f062400188a5000222fc464800f0aaa17c2007c1890006229400088bf002e22a446689231b9e18e4464800705b6006c0c488cd0bda23440028db9001e) (ReplayFast.packedGroup 4 0x6240008003001200146dc88f900f62322004c0070002038c4548115114a1a0449888c3002218ec001807b1192168c0db80090d46353c38380a1113a31cc3c88cb0801319840c18b69134236f407d8044800f062400180011172001c462855b001222fc00c895502f6223c71c88a8801306240018007118a134445c800911a200146dc85f518d2355401787e3111216b443180a3081500260c4800102b222a40018007118a156c26888b90d02003c004801518d2230c00e8361036e18ec00588a5002223cc58c87b90f1a32c45a0400b83121c5c462855b09a2055c28a800b002e16842f2878109960722004c1890c9623142ad85ff1192168c47c80090e0e06c411488c311420c4462d884115ed003e00081591152000c00388c51172003c00a8c6911860074009401783120d8438b80d702ae02340438093059209943dc87bb04fe20541d382ff02e1004e0c481b706c2134400988a511e621d43dc85f9125e222c3e28b7500b5004e0c4871701ae055c046808701260b2413287b904fe222c4d383a6801f062435886af00021a040ac88a906f2000c00388c50ab6134445c88c90b460024461863b006e208c3dd8c2909ce0f0c311817d18d206dc43882c912d6027428b8110801306244648379118a156c3208445078600b458040079172))) (q (q (ReplayFast.packedGroup 3 0x2c0028db911f2232446885f5000205644548009118a156c2688007004e230c31d872b14760a54429892f1116218437986590cae086c21d8441187a30a2005c0010006001c004800b0e2e1a0407380db001a353c1b6814f0d8a03cc1d185e701921b0c34a81c8801b1c5c09b8183186626841c9838d098a011409985e6801706240738379118a156c26882db1192168c061881f111220ec03589ed185617140768100801306240008003001600146dc88f91192002400380e3016e03ac072810e8017001c00080e311521a0449888c30c76002445f800300f206fc16c8125018e232400685a31af61a8c37180628013) (ReplayFast.packedGroup 2 0x1b8c14b889d140e0bba007c1891152230c31d81b7117e23141df8e0d0c4605f400788a505b200440e7878f0f1a04b434884e2801f33dc28a850b0126033c25e400d8002001c340817b000a002c32084cd14da02940a5806d018100160c4800b117e002446280031192014c2d180051b7200c2005c1890006)) (q (ReplayFast.packedGroup 1 0x24462855b00ba0624002800b00060024462855b09a2001c000868102f61fe445481c10a8604940db800d118618ec00786610d46353c4ed8709021a) (ReplayFast.packedGroup 0 0xc4800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446606 : (runProg 6 (evenMask 217) (s2446606,get4 s2446606 0) p2446606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h56 h58 h59 h61 h64 h91 h107 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u51 := (R (R (R Z4155 u60 60) u115 115) u124 124)
  have u63 := (R (R (R Z4166 u60 60) u124 124) u127 127)
  have good : Claims4 f s2446606 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R u51 Z1758 51),Z2547⟩,⟨⟨(R Z468 u66 66),Z3854,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1200,(R u70 Z1946 70),(R u120 Z2780 120)⟩,⟨(R u70 Z670 70),Z1482,(R Z2169 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨Z849,(R (R Z1610 u28 28) u64 64),Z2362,Z3481⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3708,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),(R Z1825 u44 44),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3885,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1275,Z1979,Z2804⟩,⟨(R u7 Z706 7),Z1502,(R Z2275 u124 124),Z3320⟩,⟨Z886,Z1636,Z2382,Z3534⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3762,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1869,(R u120 Z2685 120)⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u120 Z2040 120),(R u120 Z2891 120)⟩,⟨Z751,Z1525,Z2311,Z3376⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),(R (R Z1687 u105 105) u113 113),Z2435,Z3579⟩⟩,⟨⟨⟨Z434,Z3803,Z434,Z434⟩,(R u71 Z1150 71),(R u6 Z1909 6),(R (R Z2747 u113 113) u125 125)⟩,⟨Z633,Z1445,Z2124,(R u57 Z2926 57)⟩,⟨(R u1 Z795 1),(R u63 (R u27 Z1547 27) 63),Z2339,Z3432⟩,⟨Z1000,Z1724,Z2482,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3686,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R u107 Z1783 107),Z2557⟩,⟨⟨(R u27 Z477 27),Z3873,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1210 u72 72),(R u70 Z1951 70),Z2784⟩,⟨(R u70 Z677 70),Z1486,(R u123 (R u107 Z2216 107) 123),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z860,Z1614,Z2367,Z3491⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3715,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1077 6),Z1839,(R u51 Z2607 51)⟩,⟨⟨Z565,(R (R Z4045 u60 60) u124 124),Z565,Z565⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1997 71),(R u51 Z2819 51)⟩,⟨(R u71 Z721 71),Z1510,Z2283,Z3328⟩,⟨(R Z895 u66 66),Z1640,(R u63 Z2392 63),Z3550⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3778,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1120 7),Z1880,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z609,(R (R Z4144 u60 60) u124 124),Z609,Z609⟩,(R (R u27 Z1348 27) u59 59),(R u120 Z2049 120),(R u120 Z2897 120)⟩,⟨(R Z760 u8 8),Z1530,(R Z2326 u125 125),Z3384⟩,⟨Z964,Z1698,(R (R Z2460 u44 44) u64 64),Z3594⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3810,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),(R u6 Z1918 6),(R (R Z2752 u113 113) u125 125)⟩,⟨(R u6 Z642 6),(R Z1452 u61 61),(R (R Z2140 u44 44) u58 58),Z3158⟩,⟨(R u1 Z804 1),(R u63 (R u27 Z1553 27) 63),Z2343,Z3437⟩,⟨Z1004,Z1731,Z2486,Z3635⟩⟩⟩,⟨⟨⟨⟨Z161,Z3694,Z161,Z161⟩,(R Z1053 u69 69),Z1805,(R Z2565 u58 58)⟩,⟨⟨(R u107 Z504 107),Z3877,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1226 57),(R u7 Z1965 7),Z2788⟩,⟨(R u7 Z691 7),Z1491,(R u107 Z2253 107),(R u120 Z3304 120)⟩,⟨Z872,Z1620,Z2372,Z3510⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3739,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),Z1848,(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z575,(R (R Z4060 u60 60) u124 124),Z575,Z575⟩,Z1307,(R u71 Z2003 71),(R u63 (R u51 Z2824 51) 63)⟩,⟨(R u71 Z729 71),Z1514,Z2294,Z3337⟩,⟨(R u27 Z900 27),(R u1 Z1653 1),(R u107 Z2409 107),Z3568⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3784,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1127 7),Z1886,Z2706⟩,⟨⟨Z616,(R (R Z4159 u60 60) u124 124),Z616,Z616⟩,Z1418,(R u57 Z2070 57),(R u120 Z2903 120)⟩,⟨Z777,Z1534,Z2330,Z3390⟩,⟨(R Z976 u28 28),Z1705,Z2466,Z3602⟩⟩,⟨⟨⟨Z451,Z3823,Z451,Z451⟩,Z1168,(R u6 Z1924 6),Z2760⟩,⟨(R u6 Z650 6),Z1462,Z2154,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z811 1),(R (R Z1583 u91 91) u127 127),Z2351,Z3445⟩,⟨Z1019,(R Z1742 u66 66),(R u57 Z2496 57),Z3645⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3701,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),Z1818,Z2583⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,(R u57 Z1234 57),(R u7 Z1973 7),(R u120 Z2793 120)⟩,⟨(R u7 Z700 7),Z1496,Z2260,(R (R Z3313 u124 124) u127 127)⟩,⟨Z878,Z1627,Z2378,Z3519⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3757,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1852,(R u51 Z2651 51)⟩,⟨⟨Z579,(R (R Z4087 u60 60) u124 124),Z579,Z579⟩,(R (R Z1318 u89 89) u122 122),Z2016,(R u120 Z2886 120)⟩,⟨Z739,Z1519,(R Z2301 u61 61),Z3353⟩,⟨(R u51 (R u27 Z913 27) 51),Z1661,(R u107 Z2415 107),Z3574⟩⟩,⟨⟨⟨Z424,Z3791,Z424,Z424⟩,(R u71 Z1142 71),(R Z1900 u69 69),(R Z2722 u61 61)⟩,⟨Z625,(R (R Z1426 u91 91) u124 124),(R u57 Z2083 57),(R u120 Z2908 120)⟩,⟨(R Z786 u72 72),(R u27 Z1539 27),Z2334,Z3417⟩,⟨Z994,(R Z1716 u2 2),Z2472,Z3616⟩⟩,⟨⟨⟨Z459,Z3837,Z459,Z459⟩,(R u120 Z1193 120),(R u70 Z1938 70),Z2771⟩,⟨(R u70 Z661 70),(R Z1478 u125 125),(R Z2165 u105 105),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1587,Z2358,Z3470⟩,⟨(R Z1028 u5 5),Z1746,(R u57 (R u51 Z2503 51) 57),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R (R Z1768 u3 3) u43 43),Z2548⟩,⟨⟨(R Z469 u66 66),Z3861,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u120 Z1202 120),(R u70 Z1947 70),(R u120 Z2781 120)⟩,⟨(R u70 Z673 70),Z1483,(R u123 (R u107 Z2202 107) 123),(R Z3210 u122 122)⟩,⟨Z854,(R Z1611 u64 64),Z2363,Z3483⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3710,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1073 6),Z1828,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3886,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1277,(R u71 Z1988 71),Z2806⟩,⟨(R u71 Z714 71),Z1505,Z2276,Z3321⟩,⟨Z889,Z1637,(R u63 Z2385 63),Z3545⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3763,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),(R Z1874 u5 5),(R u120 Z2686 120)⟩,⟨⟨(R Z601 u5 5),(R (R Z4110 u60 60) u124 124),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u120 Z2043 120),(R u120 Z2892 120)⟩,⟨Z752,Z1526,Z2317,Z3378⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1693,(R (R Z2456 u44 44) u64 64),Z3589⟩⟩,⟨⟨⟨Z437,Z3805,Z437,Z437⟩,(R u71 Z1152 71),(R u6 Z1912 6),(R (R Z2748 u113 113) u125 125)⟩,⟨(R u6 Z635 6),Z1449,Z2126,(R u57 Z2927 57)⟩,⟨(R u1 Z798 1),(R u63 Z1549 63),Z2340,Z3433⟩,⟨Z1001,Z1725,Z2483,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,(R (R Z1795 u67 67) u115 115),Z2560⟩,⟨⟨(R u27 Z480 27),Z3874,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1220 27) 57),Z1952,Z2785⟩,⟨(R u70 Z679 70),Z1487,(R u107 (R Z2218 u105 105) 107),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z863,Z1617,Z2368,Z3495⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3733,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1079,Z1842,(R (R u51 Z2615 51) u59 59)⟩,⟨⟨Z566,Z4046,Z566,Z566⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1999 71),(R u63 Z2820 63)⟩,⟨(R u71 Z723 71),Z1511,Z2285,Z3331⟩,⟨(R Z896 u66 66),(R u1 Z1644 1),(R u63 Z2396 63),Z3563⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3780,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1122 7),Z1881,Z2700⟩,⟨⟨Z610,Z4148,Z610,Z610⟩,Z1412,(R u120 Z2051 120),(R u120 Z2898 120)⟩,⟨(R Z761 u8 8),Z1531,(R (R Z2327 u105 105) u125 125),Z3385⟩,⟨(R Z972 u28 28),Z1699,(R (R Z2461 u44 44) u64 64),Z3595⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3813,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1158,(R u6 Z1920 6),Z2753⟩,⟨(R u6 Z644 6),(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),Z3178⟩,⟨(R u1 Z806 1),Z1562,Z2345,Z3439⟩,⟨Z1008,Z1733,Z2487,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3696,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1055 u69 69),Z1806,(R Z2566 u58 58)⟩,⟨⟨(R u107 Z507 107),Z3878,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1967 7),(R u120 Z2790 120)⟩,⟨(R u7 Z694 7),Z1492,(R u107 Z2254 107),(R u120 Z3305 120)⟩,⟨Z873,Z1621,Z2374,Z3512⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3746,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1093 70),Z1849,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z576,Z4061,Z576,Z576⟩,Z1309,(R u71 Z2004 71),(R u120 Z2835 120)⟩,⟨(R u71 Z730 71),Z1516,(R Z2297 u61 61),Z3339⟩,⟨(R u51 Z902 51),(R u1 Z1655 1),Z2410,Z3569⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3786,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),Z1890,Z2707⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R (R Z1423 u91 91) u124 124),(R u57 Z2072 57),(R u120 Z2904 120)⟩,⟨Z778,(R u27 Z1535 27),Z2331,Z3412⟩,⟨(R Z977 u28 28),Z1707,Z2467,Z3613⟩⟩,⟨⟨⟨Z453,Z3830,Z453,Z453⟩,(R (R Z1186 u8 8) u56 56),(R u6 Z1925 6),Z2761⟩,⟨(R u6 Z651 6),Z1468,Z2158,(R (R Z3183 u58 58) u61 61)⟩,⟨Z814,(R Z1584 u127 127),Z2354,Z3446⟩,⟨Z1022,(R Z1743 u66 66),(R u57 Z2497 57),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3703,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1065 6),(R Z1820 u44 44),Z2586⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u120 Z2794 120)⟩,⟨(R u7 Z701 7),Z1497,Z2262,Z3317⟩,⟨Z880,Z1629,Z2379,Z3521⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3758,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),Z1860,(R u51 Z2657 51)⟩,⟨⟨Z580,Z4095,Z580,Z580⟩,(R (R Z1319 u89 89) u122 122),Z2022,(R u120 Z2888 120)⟩,⟨Z745,Z1520,(R Z2302 u61 61),Z3372⟩,⟨(R u51 (R u27 Z916 27) 51),(R u65 Z1670 65),(R u107 Z2419 107),Z3575⟩⟩,⟨⟨⟨Z425,Z3792,Z425,Z425⟩,(R u71 Z1144 71),(R Z1901 u69 69),(R Z2726 u61 61)⟩,⟨(R Z627 u69 69),Z1428,(R Z2086 u43 43),(R u120 Z2909 120)⟩,⟨(R Z787 u72 72),(R u63 (R u27 Z1541 27) 63),Z2335,Z3424⟩,⟨Z995,Z1720,Z2473,Z3618⟩⟩,⟨⟨⟨Z460,Z3839,Z460,Z460⟩,Z1194,(R u70 Z1940 70),(R Z2776 u56 56)⟩,⟨(R u70 Z664 70),(R (R Z1479 u89 89) u125 125),(R (R Z2166 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1589,Z2359,Z3472⟩,⟨Z1031,Z1747,(R u57 Z2505 57),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,(R u107 Z1774 107),Z2553⟩,⟨⟨(R Z472 u66 66),Z3866,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u120 Z1204 120),(R u70 Z1949 70),(R u120 Z2782 120)⟩,⟨(R u70 Z674 70),Z1484,(R u123 (R u107 Z2204 107) 123),(R u63 Z3231 63)⟩,⟨Z856,(R (R Z1612 u28 28) u64 64),Z2365,Z3486⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3712,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1836,(R Z2593 u122 122)⟩,⟨⟨Z554,(R (R Z4029 u60 60) u124 124),Z554,Z554⟩,Z1286,(R u71 Z1993 71),(R u63 (R u51 Z2817 51) 63)⟩,⟨(R u71 Z717 71),Z1508,Z2277,Z3323⟩,⟨(R Z892 u66 66),Z1638,Z2386,Z3546⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3775,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),(R Z1875 u5 5),Z2689⟩,⟨⟨(R Z602 u5 5),(R (R Z4120 u60 60) u124 124),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u120 Z2045 120),(R u120 Z2895 120)⟩,⟨Z755,Z1528,(R (R Z2323 u105 105) u125 125),Z3380⟩,⟨Z951,Z1695,(R (R Z2458 u44 44) u64 64),Z3591⟩⟩,⟨⟨⟨Z440,Z3806,Z440,Z440⟩,(R u71 Z1153 71),(R u6 Z1914 6),(R Z2750 u125 125)⟩,⟨(R u6 Z638 6),(R Z1450 u61 61),Z2135,(R u57 Z2928 57)⟩,⟨(R u1 Z800 1),(R u63 Z1550 63),Z2341,Z3434⟩,⟨Z1002,Z1727,Z2484,Z3625⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1799,(R Z2562 u58 58)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3875,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u57 Z1223 57),Z1958,Z2786⟩,⟨Z686,Z1488,(R u107 Z2250 107),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R Z866 u2 2),Z1618,Z2369,Z3508⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3735,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),Z1846,(R (R u51 Z2616 51) u59 59)⟩,⟨⟨Z569,Z4049,Z569,Z569⟩,(R Z1294 u58 58),(R u71 Z2000 71),(R u63 Z2821 63)⟩,⟨(R u71 Z726 71),Z1512,Z2287,Z3333⟩,⟨(R Z897 u66 66),(R u1 Z1647 1),(R u63 Z2398 63),Z3564⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3782,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),Z1883,Z2703⟩,⟨⟨Z612,(R (R Z4150 u60 60) u124 124),Z612,Z612⟩,Z1413,(R u120 Z2054 120),(R u120 Z2899 120)⟩,⟨Z771,Z1532,(R (R Z2328 u105 105) u125 125),Z3386⟩,⟨(R Z973 u28 28),Z1701,Z2463,Z3596⟩⟩,⟨⟨⟨Z448,Z3816,Z448,Z448⟩,Z1163,(R u6 Z1921 6),Z2758⟩,⟨(R u6 Z647 6),(R Z1454 u61 61),(R Z2142 u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z808 1),Z1563,Z2346,Z3441⟩,⟨Z1013,Z1736,(R u57 (R u51 Z2490 51) 57),Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3697,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1057,Z1812,Z2579⟩,⟨⟨(R u107 Z513 107),Z3879,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1968 7),(R u120 Z2791 120)⟩,⟨(R u7 Z695 7),Z1493,(R u107 Z2256 107),Z3306⟩,⟨Z875,Z1622,Z2376,Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3754,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1850,Z2647⟩,⟨⟨Z577,Z4077,Z577,Z577⟩,Z1312,Z2005,(R u120 Z2836 120)⟩,⟨(R u71 Z732 71),Z1517,(R Z2299 u61 61),Z3341⟩,⟨(R u51 Z905 51),(R u1 Z1658 1),Z2412,Z3570⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3787,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1130 7),Z1892,Z2710⟩,⟨⟨Z619,(R (R Z4165 u60 60) u124 124),Z619,Z619⟩,(R (R Z1424 u91 91) u124 124),(R u57 Z2074 57),(R u120 Z2906 120)⟩,⟨Z781,Z1537,Z2332,Z3413⟩,⟨Z978,Z1710,Z2470,Z3614⟩⟩,⟨⟨⟨Z454,Z3833,Z454,Z454⟩,(R (R Z1187 u8 8) u56 56),Z1926,Z2762⟩,⟨(R u6 Z653 6),(R (R Z1476 u89 89) u125 125),Z2161,Z3198⟩,⟨(R u65 Z821 65),(R (R Z1585 u91 91) u127 127),Z2356,Z3452⟩,⟨(R Z1025 u5 5),(R Z1744 u66 66),(R u57 (R u51 Z2499 51) 57),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3706,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),(R Z1823 u44 44),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,Z1269,(R u7 Z1977 7),Z2796⟩,⟨(R u7 Z703 7),Z1499,Z2264,Z3318⟩,⟨Z882,Z1634,Z2380,Z3522⟩⟩,⟨⟨⟨Z368,Z3759,Z368,Z368⟩,(R u70 Z1103 70),Z1864,Z2663⟩,⟨⟨Z590,Z4097,Z590,Z590⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2034 u8 8) u56 56),(R u120 Z2889 120)⟩,⟨Z746,Z1522,Z2304,Z3373⟩,⟨Z925,(R u65 Z1673 65),(R u107 Z2421 107),Z3577⟩⟩,⟨⟨⟨Z431,Z3795,Z431,Z431⟩,(R u71 Z1146 71),(R Z1904 u69 69),Z2736⟩,⟨(R Z628 u69 69),Z1436,Z2117,(R u120 Z2910 120)⟩,⟨(R Z789 u72 72),(R u63 Z1543 63),Z2336,Z3425⟩,⟨Z998,Z1721,Z2474,Z3619⟩⟩,⟨⟨⟨Z463,Z3840,Z463,Z463⟩,(R u120 Z1196 120),(R u70 Z1941 70),(R Z2777 u56 56)⟩,⟨(R u70 Z667 70),(R (R Z1480 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨Z845,Z1601,Z2360,Z3477⟩,⟨Z1032,(R u51 Z1749 51),(R u57 Z2506 57),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3675,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1041,(R u107 Z1777 107),Z2554⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u120 Z1207 120),(R u70 Z1950 70),(R u120 Z2783 120)⟩,⟨(R u70 Z676 70),Z1485,(R u123 (R u107 Z2206 107) 123),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z858,(R (R Z1613 u28 28) u64 64),Z2366,Z3488⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3713,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1076 6),Z1837,(R u51 Z2601 51)⟩,⟨⟨Z556,Z4041,Z556,Z556⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1994 71),(R u51 Z2818 51)⟩,⟨(R u71 Z720 71),Z1509,Z2281,Z3327⟩,⟨(R Z894 u66 66),Z1639,(R u63 Z2390 63),Z3547⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3776,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R Z1876 u5 5),(R u120 Z2692 120)⟩,⟨⟨(R Z606 u5 5),(R (R Z4137 u60 60) u124 124),(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2048,(R u120 Z2896 120)⟩,⟨Z758,Z1529,(R (R Z2325 u105 105) u125 125),Z3382⟩,⟨Z952,Z1696,(R Z2459 u64 64),Z3593⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3809,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1155 71),(R u6 Z1915 6),(R (R Z2751 u113 113) u125 125)⟩,⟨(R u6 Z641 6),(R Z1451 u61 61),(R (R Z2138 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u1 Z802 1),(R u63 (R u27 Z1552 27) 63),Z2342,Z3436⟩,⟨Z1003,Z1730,Z2485,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3691,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1051 u69 69),Z1802,(R Z2563 u58 58)⟩,⟨⟨Z501,Z3876,Z501,Z501⟩,(R u57 Z1225 57),(R u7 Z1962 7),Z2787⟩,⟨(R u7 Z688 7),Z1490,(R u107 Z2251 107),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R Z868 u2 2),Z1619,Z2371,Z3509⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3737,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),Z1847,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨Z574,Z4050,Z574,Z574⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z2002 71),(R u63 (R u51 Z2823 51) 63)⟩,⟨(R u71 Z727 71),Z1513,Z2289,Z3335⟩,⟨Z898,(R u1 Z1649 1),(R Z2404 u43 43),Z3566⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3783,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1126 7),Z1884,Z2704⟩,⟨⟨Z613,Z4151,Z613,Z613⟩,Z1415,(R Z2059 u72 72),(R u120 Z2902 120)⟩,⟨Z775,Z1533,Z2329,Z3388⟩,⟨(R Z975 u28 28),Z1704,Z2464,Z3598⟩⟩,⟨⟨⟨Z450,Z3817,Z450,Z450⟩,Z1164,(R u6 Z1923 6),Z2759⟩,⟨(R u6 Z648 6),Z1457,(R (R Z2143 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u1 Z809 1),(R (R Z1582 u91 91) u127 127),Z2348,Z3443⟩,⟨Z1017,(R Z1741 u66 66),(R u57 Z2493 57),Z3644⟩⟩⟩,⟨⟨⟨⟨Z187,Z3699,Z187,Z187⟩,(R u6 Z1060 6),Z1815,Z2580⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3880,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1971 7),(R u120 Z2792 120)⟩,⟨(R u7 Z697 7),Z1494,(R u107 Z2258 107),(R u120 Z3310 120)⟩,⟨Z876,Z1624,Z2377,Z3517⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1851,(R u51 Z2650 51)⟩,⟨⟨Z578,Z4085,Z578,Z578⟩,(R (R Z1317 u89 89) u122 122),Z2011,(R (R Z2858 u115 115) u127 127)⟩,⟨Z735,Z1518,(R Z2300 u61 61),Z3352⟩,⟨(R u51 (R u27 Z907 27) 51),(R u1 Z1659 1),(R u107 Z2413 107),Z3572⟩⟩,⟨⟨⟨Z421,Z3789,Z421,Z421⟩,(R u71 Z1139 71),Z1895,(R Z2721 u61 61)⟩,⟨Z622,(R (R Z1425 u91 91) u124 124),(R u57 Z2081 57),(R u120 Z2907 120)⟩,⟨Z784,(R u63 Z1538 63),Z2333,Z3415⟩,⟨Z990,(R Z1715 u2 2),Z2471,Z3615⟩⟩,⟨⟨⟨Z457,Z3835,Z457,Z457⟩,Z1191,(R u70 Z1935 70),Z2770⟩,⟨Z656,(R (R Z1477 u89 89) u125 125),(R (R Z2164 u105 105) u122 122),Z3200⟩,⟨(R u65 Z824 65),(R (R Z1586 u91 91) u127 127),Z2357,Z3469⟩,⟨(R Z1027 u5 5),(R Z1745 u66 66),(R u57 (R u51 Z2502 51) 57),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3707,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1069 6),(R Z1824 u44 44),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3884,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1274,(R u7 Z1978 7),Z2797⟩,⟨(R u7 Z704 7),Z1500,Z2267,Z3319⟩,⟨Z884,Z1635,Z2381,Z3524⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3760,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,Z1866,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨Z596,(R (R Z4099 u60 60) u124 124),Z596,Z596⟩,(R Z1321 u122 122),(R (R Z2035 u8 8) u56 56),(R u120 Z2890 120)⟩,⟨Z749,Z1523,Z2306,Z3375⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),(R u65 Z1679 65),(R Z2432 u127 127),Z3578⟩⟩,⟨⟨⟨Z433,Z3801,Z433,Z433⟩,(R u71 Z1148 71),Z1905,Z2742⟩,⟨(R Z631 u69 69),Z1439,Z2122,(R u120 Z2911 120)⟩,⟨Z792,(R u63 Z1544 63),Z2337,Z3427⟩,⟨Z999,Z1722,Z2476,Z3620⟩⟩,⟨⟨⟨Z466,Z3841,Z466,Z466⟩,(R u120 Z1198 120),(R u70 Z1944 70),(R Z2779 u56 56)⟩,⟨(R u70 Z668 70),Z1481,(R (R Z2168 u105 105) u122 122),(R Z3208 u125 125)⟩,⟨Z847,(R (R Z1609 u28 28) u64 64),Z2361,Z3479⟩,⟨Z1034,(R u51 Z1752 51),Z2541,Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446606 ok2446606)
