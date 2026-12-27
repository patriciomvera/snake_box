import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2462287 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3178765) (lf 155653) (lf 155653)) (node (lf 1026919682161262724) (lf 14227767313) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 117111747322053) (lf 6376054815)) (node (node (lf 1433735) (lf 3547567) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 15638257863)) (node (node (lf 118208171548823) (lf 3441003) (lf 118208171548823) (lf 118208171548823)) (node (lf 12752183446) (lf 138553901154406) (lf 12752183446) (lf 12752183446)) (lf 7583965257) (lf 132507057873101)) (node (node (lf 12684861589) (lf 14630469637) (lf 12684861589) (lf 12684861589)) (lf 139100905971885) (lf 136903762026649) (lf 16175194321))) (node (node (node (lf 73733) (lf 3326229) (lf 73733) (lf 73733)) (node (lf 2751782949) (lf 16912449553) (lf 2751782949) (lf 2751782949)) (lf 47834057990211) (lf 140202699579551)) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 5167996997) (lf 132506789388489)) (node (node (lf 7969714099905612644488) (lf 3424627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 991285) (lf 5839151123) (lf 9298240007367613317292)) (node (node (lf 10805829783) (lf 139271) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 12765570287955624935450) (lf 208915598639164))) (node (node (node (lf 1630343) (lf 3195173) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 136349643374616) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 1876131)) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421747) (lf 119860995244116) (lf 3691421747) (lf 3691421747)) (lf 14832738501) (lf 13355938164705535279146)) (node (node (lf 87421711769747) (lf 3473789) (lf 87421711769747) (lf 87421711769747)) (lf 11584834534455803985946) (lf 120960776315076) (lf 69826438291535)) (node (node (lf 270361) (lf 14227767303) (lf 270361) (lf 270361)) (lf 4228358177) (lf 6241869853) (lf 17114718431))) (node (node (node (lf 1679517) (lf 3211569) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 17046683688) (lf 4094042157) (lf 4094042157)) (lf 128106595147913) (lf 15638241445)) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33538661720085) (lf 125358956118106) (lf 33538661720085) (lf 33538661720085)) (lf 14027448519) (lf 68726792478821)) (node (node (lf 4093878299) (lf 10200743941) (lf 4093878299) (lf 4093878299)) (lf 8389107771) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 1368227) (lf 16912449543) (lf 1368227) (lf 1368227)) (lf 1663171) (lf 139103053766861) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293453) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 14630469649) (lf 56628540153895) (lf 56628540153895)) (lf 7822338331541218279556) (lf 69825364451415)) (node (node (lf 1695919) (lf 3227973) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 16040911047)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (node (lf 450613) (lf 138554169589866) (lf 450613) (lf 450613)) (lf 132505178595529) (lf 139104127639725)) (node (node (lf 1302559) (lf 15435874309) (lf 1302559) (lf 1302559)) (lf 1135011022429913244) (lf 1117012018962530456) (lf 16175145169))) (node (node (node (lf 1122437) (lf 3326231) (lf 1122437) (lf 1122437)) (node (lf 10920688686960707141640) (lf 10200875032) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98530627489893313900199942) (lf 1144036915530023070)) (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 139650460008506) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 1117024664621465828)) (node (node (lf 972865490711117960) (lf 3375481) (lf 972865490711117960) (lf 972865490711117960)) (lf 991273) (lf 51132995625029) (lf 62129856929871)) (node (node (lf 12819095707) (lf 10200743943) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 122610379350171) (lf 16980484317))) (node (node (node (lf 684626317392527492) (lf 3162407) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082649251) (lf 12214255656) (lf 102816082649251) (lf 102816082649251)) (lf 44535120453701) (lf 1925315)) (node (node (lf 83418980732527781374738436) (lf 3539287) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 131955623329876) (lf 3959873587) (lf 3959873587)) (lf 1695823) (lf 15906726059)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 120960574849172) (lf 140203907735787)) (node (node (lf 1335331) (lf 14630469639) (lf 1335331) (lf 1335331)) (lf 1441185969645944864) (lf 68725718605853) (lf 140203706269886))) (node (node (node (lf 385041) (lf 3309875) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 116560312827956) (lf 7315365933) (lf 7315365933)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 47830433718291) (lf 3391845) (lf 47830433718291) (lf 47830433718291)) (node (lf 12617949332) (lf 136354072559706) (lf 12617949332) (lf 12617949332)) (lf 14966972619) (lf 68726792478765)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 4094074925) (lf 122060287959190) (lf 9372026984762365821102)) (node (node (lf 55528088969251) (lf 10200743953) (lf 55528088969251) (lf 55528088969251)) (lf 46734412128323) (lf 1135028616763703500) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 15435874321) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412670172896167501956) (lf 69825364418639)) (node (node (lf 270353) (lf 3211591) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 7896026205551489900678) (lf 3408241) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 450601) (lf 139654083887216) (lf 450601) (lf 450601)) (lf 1080978823360086160) (lf 139104396091597)) (node (node (lf 6375612447) (lf 16107044869) (lf 6375612447) (lf 6375612447)) (lf 4228341815) (lf 52233044189259) (lf 24830951474))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (node (lf 58826892337187) (lf 109961363914776) (lf 58826892337187) (lf 58826892337187)) (lf 118210990497987) (lf 193520355475536)) (node (node (lf 10134659219) (lf 3260753) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 125357748158536) (lf 62125695672361) (lf 62125695672361)) (lf 7315628109) (lf 1117024664621449416)) (node (node (lf 50031738724379) (lf 3473785) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 1531274456545771540) (lf 62129856897071)) (node (node (lf 14966841503) (lf 12080021511) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 122060556427418) (lf 2089087))) (node (node (node (lf 368657) (lf 3506473) (lf 368657) (lf 368657)) (node (lf 1053937981860438178) (lf 14362001448) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154248) (lf 59930162274341)) (node (node (lf 99516339626131) (lf 3490139) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959840787) (lf 119861129461846) (lf 3959840787) (lf 3959840787)) (lf 7449747535) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 3506559) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 52232641372183) (lf 132507192058063)) (node (node (lf 2886000675) (lf 15435874311) (lf 2886000675) (lf 2886000675)) (lf 5570601027) (lf 8389369933) (lf 16980582641))) (node (node (node (lf 385055) (lf 3211577) (lf 385055) (lf 385055)) (node (lf 12684992683) (lf 126455917625396) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 47832446984211) (lf 3359079) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 68727060930637)) (node (node (lf 85837127663781805736280084) (lf 12482723845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107741) (lf 119311441764553) (lf 62129856946257)) (node (node (lf 55528894308389) (lf 12080021521) (lf 55528894308389) (lf 55528894308389)) (lf 55531042054213) (lf 1135028616360984732) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3178773) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 16107044881) (lf 819750800901554310) (lf 819750800901554310)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 1319057) (lf 3408201) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 1677910037) (lf 3506545) (lf 1677910037) (lf 1677910037)) (lf 8120623145) (lf 5704933443) (lf 9298240007368016167116)) (node (node (lf 4228112407) (lf 16912449541) (lf 4228112407) (lf 4228112407)) (lf 8523341879) (lf 52232909905995) (lf 16712007896))) (node (node (node (lf 581639) (lf 3490079) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 125354526933016) (lf 58827831894059) (lf 58827831894059)) (lf 118211393151171) (lf 193520221159456)) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 136352864600136) (lf 132503030849709) (lf 132503030849709)) (lf 15906480331) (lf 59930564976683)) (node (node (lf 50031738707987) (lf 3375485) (lf 50031738707987) (lf 50031738707987)) (lf 32439015923739) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 2214846489) (lf 12482723847) (lf 2214846489) (lf 2214846489)) (lf 1144019321196232862) (lf 1810525) (lf 210015244501054))) (node (node (node (lf 1286289) (lf 3309867) (lf 1286289) (lf 1286289)) (node (lf 3288703019) (lf 15704342568) (lf 3288703019) (lf 3288703019)) (lf 128106595147973) (lf 1603340847750348836)) (node (node (lf 117108525703317) (lf 3375457) (lf 117108525703317) (lf 117108525703317)) (node (lf 33538661834789) (lf 131955757547606) (lf 33538661834789) (lf 33538661834789)) (lf 6375989319) (lf 62129722712165)) (node (node (lf 981886983818403986) (lf 1089543) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 1540278906820018198) (lf 140203773485287)) (node (node (lf 11208532131) (lf 16107044871) (lf 11208532131) (lf 11208532131)) (lf 13624713411) (lf 105181121517887267174711324) (lf 17047716080))) (node (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443753096) (lf 196819494158374)) (node (node (lf 87421443301523) (lf 3506535) (lf 87421443301523) (lf 87421443301523)) (node (lf 30239992635415) (lf 139653278580836) (lf 30239992635415) (lf 30239992635415)) (lf 7583965263) (lf 110016382146554406048989228)) (node (node (lf 14832345243) (lf 14227767301) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 119311441666201) (lf 1657386792661942320)) (node (node (lf 125906229436579) (lf 12482723857) (lf 125906229436579) (lf 125906229436579)) (lf 117111478853827) (lf 8523604059) (lf 3547567))))) (node (node (node (node (node (lf 286739) (lf 3195149) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 14228267092) (lf 1368103) (lf 1368103)) (lf 125907840344261) (lf 8523604047)) (node (node (lf 1695879) (lf 3424579) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 117659958689846) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 15638257831)) (node (node (lf 118209782161559) (lf 3457387) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282282134) (lf 139653412798566) (lf 12282282134) (lf 12282282134)) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 14832345237) (lf 14630821978) (lf 14832345237) (lf 14832345237)) (lf 139100905971869) (lf 136903761928345) (lf 16175177961))) (node (node (node (lf 172037) (lf 3162391) (lf 172037) (lf 172037)) (node (lf 2751782921) (lf 16912621692) (lf 2751782921) (lf 2751782921)) (lf 56630151012419) (lf 1144036915530088654)) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 131953878499386) (lf 12819226791) (lf 12819226791)) (lf 6241755211) (lf 136904835899593)) (node (node (lf 972865490711134356) (lf 3473779) (lf 972865490711134356) (lf 972865490711134356)) (lf 3557105689) (lf 6107586627) (lf 1957999)) (node (node (lf 12819112095) (lf 1187847) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 12765561280206010400794) (lf 1711436585126035516))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 138548666662936) (lf 129204361732267) (lf 129204361732267)) (lf 8486466154191170060422) (lf 1925351)) (node (node (lf 46732801155093) (lf 3424599) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 15906480325) (lf 1630362445917274154)) (node (node (lf 120407194837147) (lf 3506557) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 69826438291503)) (node (node (lf 88521290514576) (lf 14228185172) (lf 88521290514576) (lf 88521290514576)) (lf 516129) (lf 51133398294605) (lf 17114718399))) (node (node (node (lf 1679533) (lf 3309873) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 100067638165556) (lf 7315267629) (lf 7315267629)) (lf 119311039013061) (lf 15906676933)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11363464594523139899412) (lf 126458467762266) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14966989007) (lf 59930565189709)) (node (node (lf 6241361947) (lf 10201636888) (lf 6241361947) (lf 6241361947)) (lf 68723570860085) (lf 119311441649815) (lf 9372026984762366017742)) (node (node (lf 1400995) (lf 16912539772) (lf 1400995) (lf 1400995)) (lf 1613893) (lf 139103053766813) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 14630920282) (lf 56628003266595) (lf 56628003266595)) (lf 8412634141899923931268) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 3293509) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 128655075131446) (lf 4228243499) (lf 4228243499)) (lf 129206509478091) (lf 16040911015)) (node (node (lf 118209782210711) (lf 3309935) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691421737) (lf 139653681234026) (lf 3691421737) (lf 3691421737)) (lf 132505178579145) (lf 139104396091621)) (node (node (lf 2214846491) (lf 15436128358) (lf 2214846491) (lf 2214846491)) (lf 1135011022429847708) (lf 1117012018962432152) (lf 16175145137))) (node (node (node (lf 1220741) (lf 3162395) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 98966247473176) (lf 1400875) (lf 1400875)) (lf 98531217785703672605851654) (lf 1144036915261587614)) (node (node (lf 3422740499) (lf 3178833) (lf 3422740499) (lf 3422740499)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 1080992019110461640)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 991257) (lf 46734814781461) (lf 62129856929839)) (node (node (lf 14966579355) (lf 10201653272) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 121510733373595) (lf 16980484285))) (node (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 12482723880) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142154308) (lf 1925283)) (node (node (lf 86321931657363) (lf 3359067) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691405347) (lf 136353669906516) (lf 3691405347) (lf 3691405347)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 102815008776339) (lf 3408255) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 6241820749) (lf 17114833145))) (node (node (node (lf 647185) (lf 3424565) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651620) (lf 117659824472116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128106595131529) (lf 130307766132901)) (node (node (lf 47830836387863) (lf 3424613) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148048020) (lf 138553095848026) (lf 12148048020) (lf 12148048020)) (lf 16040714443) (lf 68727060930661)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 4094074909) (lf 118761685827734) (lf 9372026984762097385646)) (node (node (lf 55528357404707) (lf 10201735192) (lf 55528357404707) (lf 55528357404707)) (lf 55531042021443) (lf 995415378645057692) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3260687) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 15436226662) (lf 100617059360931) (lf 100617059360931)) (lf 1630279) (lf 69825364418591)) (node (node (lf 401425) (lf 3227975) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 132506789404901)) (node (node (lf 7896026205551422750854) (lf 3441009) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 450585) (lf 138555109113976) (lf 450585) (lf 450585)) (lf 1080978823225868432) (lf 139104396091565)) (node (node (lf 2080595991) (lf 16107217008) (lf 2080595991) (lf 2080595991)) (lf 4228341807) (lf 51133398278219) (lf 2039929))) (node (node (node (lf 73735) (lf 3440925) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 116558433779736) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 193520355475488)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 126457259802696) (lf 7583703085) (lf 7583703085)) (lf 14027432139) (lf 1925227)) (node (node (lf 32437673615379) (lf 3506553) (lf 32437673615379) (lf 32437673615379)) (lf 33539064487963) (lf 1531270608053633044) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 12080701492) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 860289795624386718) (lf 999920078253801626) (lf 69826438225983))) (node (node (node (lf 630801) (lf 3162411) (lf 630801) (lf 630801)) (node (lf 1053944578930204834) (lf 14630469672) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1477224663142137864) (lf 195720318328900)) (node (node (lf 117108525670547) (lf 3277149) (lf 117108525670547) (lf 117108525670547)) (node (lf 92484965266054652776169490) (lf 125358687682646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5302214727) (lf 15772246187)) (node (node (lf 837756402579759250) (lf 3539327) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 1540282755446358086) (lf 132507192058031)) (node (node (lf 3422871587) (lf 15436144742) (lf 3422871587) (lf 3422871587)) (lf 5033746499) (lf 8389369885) (lf 139654890193136))) (node (node (node (lf 647199) (lf 3359035) (lf 647199) (lf 647199)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 47832447049751) (lf 3408231) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405335) (lf 131956697071716) (lf 3691405335) (lf 3691405335)) (lf 8781650092566125297862) (lf 68727060930605)) (node (node (lf 10805813403) (lf 12483338298) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 136903762043093) (lf 62129856946225)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 55531042086981) (lf 1826911) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3195157) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 16107315312) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 1450129) (lf 3424585) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 1053962173398212802) (lf 132506789404873)) (node (node (lf 84122774184073) (lf 3539313) (lf 84122774184073) (lf 84122774184073)) (lf 8120623129) (lf 5704933395) (lf 9298240007368016167084)) (node (node (lf 6375858207) (lf 16912523388) (lf 6375858207) (lf 6375858207)) (lf 8523341871) (lf 50033349713947) (lf 2072701))) (node (node (node (lf 1122439) (lf 3522847) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 126454038577176) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 1892581)) (node (node (lf 46730922074131) (lf 3473749) (lf 46730922074131) (lf 46730922074131)) (node (lf 97318457409680) (lf 138551887888456) (lf 97318457409680) (lf 97318457409680)) (lf 14027432133) (lf 1630363545496281162)) (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94902964506261946789871642) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 270367) (lf 12483354682) (lf 270367) (lf 270367)) (lf 1144019320927797406) (lf 6241869909) (lf 1720444884026638398))) (node (node (node (lf 1417361) (lf 3457325) (lf 1417361) (lf 1417361)) (node (lf 3020251173) (lf 16107044904) (lf 3020251173) (lf 3020251173)) (lf 110514274869385) (lf 1603340847750348836)) (node (node (lf 117110136316053) (lf 3408225) (lf 117110136316053) (lf 117110136316053)) (node (lf 33538661834773) (lf 136353804124246) (lf 33538661834773) (lf 33538661834773)) (lf 7449731143) (lf 68727060930667)) (node (node (lf 1286173) (lf 1187845) (lf 1286173) (lf 1286173)) (lf 4094124085) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 11476967587) (lf 16107233392) (lf 11476967587) (lf 11476967587)) (lf 1614019) (lf 121510733455565) (lf 17047683312))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 100615582834835) (lf 3539303) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437260579116744491030) (lf 128658296356966) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436448841) (lf 110016824881924623227781164)) (node (node (lf 10805813397) (lf 14228168788) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 136903762043033) (lf 1657386792527724592)) (node (node (lf 125906229502117) (lf 12483436602) (lf 125906229502117) (lf 125906229502117)) (lf 125907571876035) (lf 6376087583) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 3244301) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 14362001425) (lf 56627600613411) (lf 56627600613411)) (lf 125908377215173) (lf 8523603999)) (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 131407277777095)) (node (node (lf 100615985488019) (lf 3342701) (lf 100615985488019) (lf 100615985488019)) (node (lf 104465886920854) (lf 131957099724906) (lf 104465886920854) (lf 104465886920854)) (lf 114912858317001) (lf 139104127639781)) (node (node (lf 14832607389) (lf 15301640197) (lf 14832607389) (lf 14832607389)) (lf 851282596235411612) (lf 1117012018962530504) (lf 16175177937))) (node (node (node (lf 303109) (lf 3211543) (lf 303109) (lf 303109)) (node (lf 3288670245) (lf 17046683665) (lf 3288670245) (lf 3288670245)) (lf 56630687883331) (lf 1004422578034032798)) (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 136351925076026) (lf 16040452263) (lf 16040452263)) (lf 7315497035) (lf 136905372803273)) (node (node (lf 972861642219094152) (lf 3506547) (lf 972861642219094152) (lf 972861642219094152)) (lf 8120606761) (lf 6107586579) (lf 62129856929895)) (node (node (lf 14966595743) (lf 1105937) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 12765570287405265141786) (lf 1711436585126035516))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 139648178307096) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 1892547)) (node (node (lf 46732801187861) (lf 3473751) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 15906611405) (lf 1630363545428901930)) (node (node (lf 102814874558611) (lf 3539325) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 120960776315028) (lf 110620845065368920025317422)) (node (node (lf 88521290481808) (lf 14362001415) (lf 88521290481808) (lf 88521290481808)) (lf 4228259873) (lf 68725718605909) (lf 17114587327))) (node (node (node (lf 918828892453732484) (lf 3227955) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 102266661453876) (lf 4094009381) (lf 4094009381)) (lf 128107132035269) (lf 15906676901)) (node (node (lf 7822230220957885309060) (lf 3539297) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103915996881045) (lf 128657491050586) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 59930565189677)) (node (node (lf 2214830101) (lf 327685) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 122609976533143) (lf 9372026984762366017710)) (node (node (lf 1351717) (lf 17046683655) (lf 1351717) (lf 1351717)) (lf 46734143692867) (lf 139103053717709) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 15301640209) (lf 56628540137507) (lf 56628540137507)) (lf 8412670170696942895236) (lf 69825364451407)) (node (node (lf 1187857) (lf 3342661) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 131953610063926) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 15503777959)) (node (node (lf 6715326495144419672198) (lf 3342703) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421721) (lf 136355548954736) (lf 3691421721) (lf 3691421721)) (lf 941365585509941392) (lf 132507057823949)) (node (node (lf 2214846487) (lf 15704342533) (lf 2214846487) (lf 2214846487)) (lf 1135011022027194524) (lf 1117012018828214424) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 3195163) (lf 1351813) (lf 1351813)) (node (lf 32438747504683) (lf 100065759117336) (lf 32438747504683) (lf 32438747504683)) (lf 98531217821735768159698950) (lf 6376104017)) (node (node (lf 5570224147) (lf 3211601) (lf 5570224147) (lf 5570224147)) (node (lf 7583703087) (lf 117661166649416) (lf 7583703087) (lf 7583703087)) (lf 6241755205) (lf 1117020816129425608)) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (lf 8120508441) (lf 51132995510293) (lf 69826572574823)) (node (node (lf 12819095703) (lf 327687) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 122610245001371) (lf 16980353213))) (node (node (node (lf 900799099506311300) (lf 3309863) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 129205167022243) (lf 13422362664) (lf 129205167022243) (lf 129205167022243)) (lf 12101424440460528091144) (lf 1053968771944300706)) (node (node (lf 99516071190675) (lf 3391835) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691405331) (lf 138552693194836) (lf 3691405331) (lf 3691405331)) (lf 5436465223) (lf 16040943819)) (node (node (lf 120407194820755) (lf 3441023) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 1761367) (lf 132507192090799)) (node (node (lf 2885984291) (lf 15301640199) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 8389369941) (lf 17114833137))) (node (node (node (lf 385031) (lf 3522871) (lf 385031) (lf 385031)) (node (lf 11879686315) (lf 119858847760436) (lf 11879686315) (lf 11879686315)) (lf 128107668906121) (lf 128108474179749)) (node (node (lf 47832447000599) (lf 3457381) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366241058964) (lf 139652607492186) (lf 103366241058964) (lf 103366241058964)) (lf 14966972615) (lf 62129722662989)) (node (node (lf 6241361941) (lf 12214255621) (lf 6241361941) (lf 6241361941)) (lf 8389107765) (lf 999917878962077846) (lf 9372022478413690945710)) (node (node (lf 55528894275619) (lf 327697) (lf 55528894275619) (lf 55528894275619)) (lf 46734412161093) (lf 1135028616763703452) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 15704342545) (lf 127005875298467) (lf 127005875298467)) (lf 43435608825923) (lf 122610245099727)) (node (node (lf 663569) (lf 3342663) (lf 663569) (lf 663569)) (node (lf 91277957943850287122169894) (lf 109963645616186) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 129207314768067) (lf 136904835916005)) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 991287) (lf 139654620758136) (lf 991287) (lf 991287)) (lf 5839167571) (lf 139104127590605)) (node (node (lf 4228112411) (lf 16643981317) (lf 4228112411) (lf 4228112411)) (lf 4228341791) (lf 51133398278171) (lf 3080313))) (node (node (node (lf 188423) (lf 3490077) (lf 188423) (lf 188423)) (node (lf 32438747488291) (lf 117657945423896) (lf 32438747488291) (lf 32438747488291)) (lf 127007486189767) (lf 1585318752055590944)) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (node (lf 7583703081) (lf 128656283091016) (lf 7583703081) (lf 7583703081)) (lf 13758980293) (lf 61030211084363)) (node (node (lf 50029859659795) (lf 3187075) (lf 50029859659795) (lf 50029859659795)) (lf 33539064422427) (lf 12544200348022960848916) (lf 69826572574767)) (node (node (lf 1318945) (lf 12214255623) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 120960977551514) (lf 210015244632158))) (node (node (node (lf 630813) (lf 3195179) (lf 630813) (lf 630813)) (node (lf 1053944579064422562) (lf 15301640232) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 114912455614661) (lf 195720318328868)) (node (node (lf 117110136283283) (lf 3342685) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 126458199326806) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 12617996332616565440534) (lf 140203907735759)) (node (node (lf 3422904355) (lf 15704342535) (lf 3422904355) (lf 3422904355)) (lf 11880072519325024026691) (lf 68725718556749) (lf 139654890193136))) (node (node (node (lf 647215) (lf 3391803) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 131953475846196) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 196819964190790)) (node (node (lf 84022336846697872777953286) (lf 3424615) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691307031) (lf 136354743648356) (lf 3691307031) (lf 3691307031)) (lf 1712209) (lf 68726792429645)) (node (node (lf 10537361557) (lf 13422362629) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 119311441764505) (lf 1657386792662171728)) (node (node (lf 88253503491431971867082756) (lf 12214255633) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 97926090784102505085681668) (lf 6376087639) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3227925) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981061849222) (lf 16643981329) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 56630151028807) (lf 140202699612319)) (node (node (lf 1712273) (lf 3457353) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 1679437) (lf 136904835915977)) (node (node (lf 119307280507029) (lf 3359091) (lf 119307280507029) (lf 119307280507029)) (lf 434217) (lf 6107619411) (lf 8855504637150434525356)) (node (node (lf 86441664369572614550798358) (lf 17046683653) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341855) (lf 12765570287955625001034) (lf 208915598770268))) (node (node (node (lf 1237127) (lf 3522851) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 128653061865496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023109831) (lf 1925349)) (node (node (lf 46731190509587) (lf 3490133) (lf 46731190509587) (lf 46731190509587)) (node (lf 131953275027600) (lf 139651399532616) (lf 131953275027600) (lf 131953275027600)) (lf 14832771277) (lf 1630363545496281130)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455804051498) (lf 119311307415701) (lf 69826438324303)) (node (node (lf 2214830105) (lf 13422362631) (lf 2214830105) (lf 2214830105)) (lf 516157) (lf 6241869901) (lf 1720444884026638398))) (node (node (node (lf 1679505) (lf 3440943) (lf 1679505) (lf 1679505)) (node (lf 7315234859) (lf 16643981352) (lf 7315234859) (lf 7315234859)) (lf 119311039013063) (lf 15906709733)) (node (node (lf 117110136348821) (lf 3440993) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (lf 7449862223) (lf 62129722712141)) (node (node (lf 2214830107) (lf 1089553) (lf 2214830107) (lf 2214830107)) (lf 4094124077) (lf 12617996332616565440534) (lf 140203773485231)) (node (node (lf 1351843) (lf 16643981319) (lf 1351843) (lf 1351843)) (lf 13624729795) (lf 139103053766869) (lf 16913465584))) (node (node (node (lf 1695889) (lf 3375425) (lf 1695889) (lf 1695889)) (node (lf 15906349229) (lf 102266795671606) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 1612349146650951718)) (node (node (lf 118207768879251) (lf 3359083) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 131956831289446) (lf 105015642742935) (lf 105015642742935)) (lf 62127843418185) (lf 132507057873125)) (node (node (lf 12684894365) (lf 14362001413) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 136903762026697) (lf 16175194349)) (node (node (lf 810742502000967812) (lf 13422362641) (lf 810742502000967812) (lf 810742502000967812)) (lf 117111747289283) (lf 6376054863) (lf 3178761))))) (node (node (node (node (node (lf 548899) (lf 3260685) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 14362484822) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 52232909938767)) (node (node (lf 1695903) (lf 3195205) (lf 1695903) (lf 1695903)) (node (lf 4228259887) (lf 125356540198966) (lf 4228259887) (lf 4228259887)) (lf 12175328513094859710530) (lf 131407277777063)) (node (node (lf 118208171532435) (lf 3211631) (lf 118208171532435) (lf 118208171532435)) (node (lf 104465886920854) (lf 136355146301546) (lf 104465886920854) (lf 104465886920854)) (lf 132505178595533) (lf 139104127639757)) (node (node (lf 8117414157133615939732) (lf 15301910628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429913260) (lf 977398781112287384) (lf 16175177905))) (node (node (node (lf 565253) (lf 3277079) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 17046839422) (lf 26940786647049) (lf 26940786647049)) (lf 56630687948871) (lf 1144036915530088606)) (node (node (lf 5570207763) (lf 3260747) (lf 5570207763) (lf 5570207763)) (node (lf 16040583343) (lf 138550948364346) (lf 16040583343) (lf 16040583343)) (lf 5436448837) (lf 9150666052579048063176)) (node (node (lf 972865490711134344) (lf 3252619) (lf 972865490711134344) (lf 972865490711134344)) (lf 335897) (lf 1744981) (lf 69826572574827)) (node (node (lf 10671579287) (lf 1187975) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 122610379350219) (lf 1711436585126035516))) (node (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 12080021544) (lf 129205167038635) (lf 129205167038635)) (lf 1646665) (lf 1892515)) (node (node (lf 83417800140907063963435012) (lf 3490135) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 128657088397396) (lf 3557187603) (lf 3557187603)) (lf 8707854109071898132676) (lf 15906726091)) (node (node (lf 120407060603027) (lf 3359103) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 118761551593620) (lf 110621361574202983892762670)) (node (node (lf 88521156264080) (lf 14362402902) (lf 88521156264080) (lf 88521156264080)) (lf 499761) (lf 51133398294557) (lf 140203773386943))) (node (node (node (lf 253969) (lf 3277107) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 109963242962996) (lf 7315234853) (lf 7315234853)) (lf 114912455598217) (lf 15369543845)) (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (node (lf 12617949348) (lf 131956025983066) (lf 12617949348) (lf 12617949348)) (lf 13893198023) (lf 68726792478797)) (node (node (lf 4093911069) (lf 1089576) (lf 4093911069) (lf 4093911069)) (lf 68723570860061) (lf 122060287959238) (lf 8855513644349823500462)) (node (node (lf 24741763391523) (lf 17046757502) (lf 24741763391523) (lf 24741763391523)) (lf 55530236715075) (lf 139103053717661) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 15302008932) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172895966150788) (lf 69825364451359)) (node (node (lf 139273) (lf 3162439) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 7895918115861830975622) (lf 3375473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120623157) (lf 138554572243056) (lf 8120623157) (lf 8120623157)) (lf 1080978823360118928) (lf 132507057823917)) (node (node (lf 4228128799) (lf 15704563818) (lf 4228128799) (lf 4228128799)) (lf 1564735) (lf 1794139) (lf 679987))) (node (node (node (lf 1613957) (lf 3244315) (lf 1613957) (lf 1613957)) (node (lf 58827026571307) (lf 102264782405656) (lf 58827026571307) (lf 58827026571307)) (lf 113812943986883) (lf 6376005665)) (node (node (lf 3422773267) (lf 3244369) (lf 3422773267) (lf 3422773267)) (node (lf 3288703017) (lf 119860189937736) (lf 3288703017) (lf 3288703017)) (lf 7315497029) (lf 1117024664621465800)) (node (node (lf 32437539397651) (lf 3449251) (lf 32437539397651) (lf 32437539397651)) (lf 11511308763640348606488) (lf 1531274456545771588) (lf 62129856897103)) (node (node (lf 14966579351) (lf 1105960) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 122060556427466) (lf 139104060407996))) (node (node (node (lf 237585) (lf 3408169) (lf 237585) (lf 237585)) (node (lf 837765199746654370) (lf 14227767336) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477220814650114056) (lf 1876069)) (node (node (lf 117108257235091) (lf 3440987) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840803) (lf 139652204838996) (lf 3959840803) (lf 3959840803)) (lf 6376005711) (lf 16040943787)) (node (node (lf 120409073901723) (lf 3473791) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 52232641470535) (lf 140203907735783)) (node (node (lf 3422855203) (lf 15301927012) (lf 3422855203) (lf 3422855203)) (lf 5033730115) (lf 6241820701) (lf 17114800369))) (node (node (node (lf 647175) (lf 3178809) (lf 647175) (lf 647175)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 47830836371475) (lf 3506533) (lf 47830836371475) (lf 47830836371475)) (node (lf 103366241058964) (lf 126459138850916) (lf 103366241058964) (lf 103366241058964)) (lf 16040714439) (lf 62129722662957)) (node (node (lf 6241624093) (lf 12214902838) (lf 6241624093) (lf 6241624093)) (lf 8389107757) (lf 122060220711062) (lf 1974385)) (node (node (lf 55528357437477) (lf 1187880) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 1135028616763637916) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3326223) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 15704662122) (lf 127005875364007) (lf 127005875364007)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 1187977) (lf 3375433) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 981897982156300482) (lf 128108608659657)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691323417) (lf 139654889193596) (lf 3691323417) (lf 3691323417)) (lf 6107603027) (lf 139104127590573)) (node (node (lf 6375596059) (lf 16644087928) (lf 6375596059) (lf 6375596059)) (lf 8523341883) (lf 51133398212635) (lf 16712016089))) (node (node (node (lf 319495) (lf 3440927) (lf 319495) (lf 319495)) (node (lf 58827026554915) (lf 119856968712216) (lf 58827026554915) (lf 58827026554915)) (lf 127008023060679) (lf 193520355377184)) (node (node (lf 84672462880915) (lf 3391829) (lf 84672462880915) (lf 84672462880915)) (node (lf 91882494582086001678942224) (lf 131954818023496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832738507) (lf 61030211084331)) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (lf 34638576115739) (lf 1531274456545656852) (lf 69826438324327)) (node (node (lf 2214846489) (lf 12214919222) (lf 2214846489) (lf 2214846489)) (lf 1144019321196298398) (lf 122060489179290) (lf 210015244632126))) (node (node (node (lf 9887797121271134814212) (lf 3244331) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 15435874344) (lf 1417261) (lf 1417261)) (lf 119310502125765) (lf 195719848296484)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187605) (lf 128657222615126) (lf 3557187605) (lf 3557187605)) (lf 7449731147) (lf 1941613)) (node (node (lf 981886983952629915) (lf 1105925) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466155389082) (lf 1540282755446358038) (lf 140203907735727)) (node (node (lf 10699336765825203077155) (lf 15704580202) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 13356277955) (lf 68725718556701) (lf 17047716088))) (node (node (node (lf 9961593105864873607174) (lf 3440955) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 196819964190758)) (node (node (lf 84023517546404981246148614) (lf 3457383) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638307680295) (lf 138553766936676) (lf 34638307680295) (lf 34638307680295)) (lf 5436465225) (lf 68726792429613)) (node (node (lf 12684861595) (lf 13422862408) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 136903762043081) (lf 1657386792662171696)) (node (node (lf 99517413499043) (lf 12215001142) (lf 99517413499043) (lf 99517413499043)) (lf 97926681079912863791333380) (lf 6376087631) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 16644186232) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 140202699579599)) (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 5436448843) (lf 136905372803301)) (node (node (lf 720660063086346376) (lf 3391859) (lf 720660063086346376) (lf 720660063086346376)) (lf 434201) (lf 5839151171) (lf 9298226494919463764140)) (node (node (lf 10805829787) (lf 17046741118) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 12765570287955625000986) (lf 208915598770236))) (node (node (node (lf 1368199) (lf 3178789) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 131951596797976) (lf 96218878664867) (lf 96218878664867)) (lf 7896134315035445444742) (lf 1876163)) (node (node (lf 46732801122323) (lf 3359063) (lf 46732801122323) (lf 46732801122323)) (node (lf 131953275011216) (lf 117661971955796) (lf 131953275011216) (lf 131953275011216)) (lf 15906513101) (lf 13355938164705535279146)) (node (node (lf 10404369013426501148690) (lf 3441021) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11584834534455804051482) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 270365) (lf 13422878792) (lf 270365) (lf 270365)) (lf 4228358193) (lf 8389369947) (lf 1720444884026638398))) (node (node (node (lf 1417373) (lf 3457327) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 16912449576) (lf 3288703013) (lf 3288703013)) (lf 128107668906183) (lf 15638241477)) (node (node (lf 6641530511650192507012) (lf 3473761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557072917) (lf 139652339056726) (lf 3557072917) (lf 3557072917)) (lf 14027448523) (lf 62129722712109)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 4094124061) (lf 122610110881991) (lf 140203773452495)) (node (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (lf 1630403) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 1302663) (lf 3522881) (lf 1302663) (lf 1302663)) (node (lf 8707709976289488486564) (lf 109963377180726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829174300739) (lf 16040927463)) (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (node (lf 12752183462) (lf 136354877866086) (lf 12752183462) (lf 12752183462)) (lf 7583965261) (lf 139104396091627)) (node (node (lf 14832378013) (lf 14362386518) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 119311307448473) (lf 16175194345)) (node (node (lf 1026915284114751620) (lf 13422960712) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125908377182403) (lf 8523604055) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2462287 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x27fc2be8583140627ac1f983eb0a2a32f429885cf00ae20043f087df0012027c07082ea997b268c4ad808d017603045a24cbb8fa21c7a65ac7d1144519464f783f1140632c432881f113e624ec65a4cb985921e4265bc35905cd32ce03d8079196532d62c089eb03ca01ec03c89a7062e27dc17582e701aa0d64087879f0602288c659c7cb06f60ee2658c5770ae627fc1f88a02995f1b643294b578012212c3f1c9370fc51f963f283eb16ad2d3e0df8b41969e01da424c05716822122656c0ed0ab132ae04e809b00ba016c3a787cd0e3e1e32654cc3d0895329e20f85010eea243c59dc9491675329636286bd094a1212651c73717b1328628a8a0697c7030c5f14c9f9002015a647c5f30bf2323a64ecb251259326e3f8893b1909326628a8c97818614c264ac32d13dd324e1f88652992324ac3ca4c8f8b5e282a5decbbd0ca532362a985331917104c1f1847296971f845a54c89883e154a643c933177e14c2642c36d0f41320e23989fe99030fc463fc653177614ba485c0770e8a205446b890a98fb08cc11d859f0b3a04c409c848308fa2d1263dc3970f75228649a88a087130f6425a840e870f0e2402f838698f307641754c778982102263ac4c1081d31ce56f8573159d31c62db85af0ade02d42f1815288bb15a422e856e96a7178c5a94c6f8aea15aa636cb6f0f29319e633800098d72534634cbf90f29227648b889c976b2ed43ca4c6786522592632c5f50c6531861cf8c149733009c0108b9898bf1a342b74c1b976e24aa5ecc3990f6d227e10183028003000418e896490df1e74226cbb1127103de2bd8798800325a44ca8001089a1e5c602896101ce256c4ab80250042007c62f896d06020c0c1018c611322259415a8229109e1fc445b88e918c6013409280db183500064ca844d180a039c01280210002255462f896d01ee0c04181882304061f84437832f18c2264415a8229109e21443f887f711d2227c631897517b22642631c6a3188931863cb8c0512c2039c4ad8957003e1a940268127024a05ec0d181c298bf0c444b2444d980a25843cc857b089a25f262ec7fb128e305262dc5ff18ad31661b68ba698af0e643dc4c55883e17fc629cc1518a32e742a94c4f925e230a626cb590aa515464a488be889b30144b08027004231344ce87cb0f9e26644c887990b02160c4bc897517d2173428088b70fe2226446d844d0aa218c2626cc0512c2039c62687990b0225e45f48b55182931361c78399060225b2625cb8f11cd312634f8c44988f06d40934c4598422612617c41f0ce9300e2678c0297b3009c0108c2e902f009c0118bd88fdf01dc3f7881698870d8c19f4c418a0218da61fcc290f6930f64788949112d30ee28e85f50b3d30e60a885b6986f30042294c0b981614da61ac8b7127a236a619c3d7088130c63a087b4985f14042294c2d82a20d5a615c70d00c930a65d888e6984f06c4612c2a30771308e5de8b8c9843009c01286568e271c443894c1f964622e260ec72d0ce9306e5f4897898331cb433b4c1787520d4260ac5ff0f71304e3198c118f6a303e5d888d8981b0a8c0454c0b9172302631c8c078fe62372602c32712c922f645e87a10fee250a5aacb55128d300e26887b4980322645ffc93d11d11c4e389806497fb1cdc33e4bfb880215025fcc7f3125920ae49a882a97ef1ee426e87b6901f01dc09e880f105b24dc4164bf58dd619525f9c55309b61ed25f8c7330f692fbe3fd8bed928e1ee25f5c37b06a12fa6013802317c52f9e4988b6b0ced2f96203806497c714542994be186c21e825efc61517bb124c2db4bdb8e2e01925ecc5cd0a6d2f5e21d856e97ab1e845e9c92b17a324f449d4bcf8b7e2f363f8893b0f412f2e2b987989727009c0118b92979317cc3dc4bc78fe223ca5e2c5f90f712f0e30c856e97831fec4a387b6977f1fdc45e4bbd8a662eee476891711752ee644c8bb7927a22da5dac7b7176724a45d8c949128d2ebe33a8bad971e24a25d5c92d125e244a5d4c6170add2e9e2df87a090e71fec4394ba58d361d3c3484ba3880a11e25d0c7f7113d2e7e213855309ba19d25cec8c3125e25325cdc8111127249c4494b99883e113a303c51d0c0e2e5e2138552972b104c33a4b938a2e14ca5c8c5710ad52e3e4a488f0971b0fc432b4b8b8ae615a25c4c28304792e1e1e784a1090a0fdc5c2c8a1126a22125c1c76109de022a5c0c6d90d792dfe37086ba96fb24e447ec94911f92dee323801c96f312e4139806496ef18fc5b94b75897216d25b9c64100392dc6120835296df23a449e892a96db03cc0788b2a96d7245c47b4b69817214c25b3c3ad0c421f225b2c18506a12d8e1a881b10b612d860a885b096bf1fd44764b5d87e214ba5adc5570a622d665aa88be96af1f8c0044b558ff622d25a1c00903e62d0a5a9c5e100c92d461bf8b38969f203c401c0570fca200a5a6c7250ced2d2e3ef800896931924325801c968f03145a2c0091687015c3ef8b41926a200259ecb3d10192cfe45f87fb12521e5259ec93511552cee478867496731c243838064966f124c59ac61b0b5d2cce1cf87b696631bac597c36d0f3d2cb621b8566965708341078b29801201dc3f18937101d2c9e4078076964b1e74591c7f3127d2c86081856a963f036c2a34b1d862a0ca45244b1b85ce2c6618a832114c5) (ReplayFast.packedGroup 6 0x15a6a6c09d01361ea43c64d41928e1fec49487950fa2287a5caca271a0216e42f98d4d13fe2e5450f879512521fec4a38c8b1a82285a6a8c35113f535063218a270be6284c39687b4972b289c2f9809d012e01744af85771a82284c3968b95142e18f4324840f08e2104c33a8c3f91ea1fcc4a687b4972b1cb43da8947129a1fec3f9890f11ea2e543518677141e27bc36c8c3f1a9f087c3bb4b95813a025c5ca84769a9b34dc46c87fb128e352e6a58c8b142d352e3da872d1a93190c5094d478dae194a5cdcb9b00ed35163ca8d431251301e69b8c070f29350e3fd894718ad350604e80971a7f10dc34e857708ed34f62bb87989a7707043194d39841219da69bc5010c612f1e10487910cee2f1c48f4d35929a34ce49788f49a6325445df852e923b24743c84d2f8206049a696c05912be040c08480e09a57017402c85f09a0301f403c862b00ba016468085f09a530c544fb4d2786b60cfa3fbccd90fee2462692c01700321932683c8c1127a247a680cd011a0d2d6628a841f07e2154c5ac852e9a47027404b807d134e01744af8445081e11ca5bdc9a712be19145bd4d218132025c195812713d5301e603892c989b31346734d1f864227ca64acc9513d5347604c809700f2269c094810e96b714545ad4d1b8aa224a268bc0b90186345a68cc0ed0aad2cc650b8cb30caa23ac3f9893f0ae6281c660887f0f96288c6688b3106b2345e17489f29a271f3c6604d05856a1dda664c38f060227da660ca27142e1e5c659864f0bfe30fc50d8cc10caa239c3fd8947013a026c02e805b1a251fd628a852e878f1e5c50b87f50f96288c37083c6991b1f2c51147f5999215f45018a17144e17fc64687f51436322e39387b48feb332451385ff0afa280c28a8cb3142e027404b8cc11a0a22d445d87fb0fea22fc476855319161962682c57d1406339c2e68cb4991b145404e8097128e25343fd87f3116a230c6464cf1882611ca664c9ff142e32cc327809d0136017402d8cf1144e17fc61f8a1b1992195447387fb11e2251c6828d138f6a1c8c65dccbb0f1934462ee85ae987f1b643938c3f0ca933c650b8cb30f9e286c36c8cf7142e1b6467883c69993285c660c6e1196921fe6598a17017233044f58cc9144634445018d130af6160c50389ff0a2a0fc429988bb0fea23b443f86589a27287c6598cc113d634445018d13140e15e44ff8d1598da2e32689ca1f198227ac688854d0b0a111c50b8cb3198227ac68880b91992288c50185151346256c0468795125224ac3fd87f1117e251c45b88e919ce14cc32a8cc50b9e0fac37286d900ae286c40087cd0fc2289c44785ff0f6a154c39e8737085534462c08d0f943e340619489ee99931b846648a030b02342450f4cc98b9a1e7449f87f3117223ac6738cc9140d33066598d01198234241e38a1e9a1b17fc5134ce78a2a14c21e3ca171966288c02e805b0c9e1c7c04e809b0caa239c47488eb0ff61fc43f98947122224fc668879d0b9a280c2be857313fe281c3cb83c714361e343e78ce6878f0f1c66c4d0b837218da684cc6d0ca9330666087cb19d9341e3e58a1e9a0b1a6467a8a129a07017402c8d0499ff07046204cc19982193c02e805b00b2340c67f871d0f5e341629d85ea9a07285c5138cc1022a193c03e807b00ba016c02c895f0656287c3e88a1b0e3a1c9c3d781c10b7214ec0708017003202cc128849906aa16dc4fd85f30c66303c63d4d01942e1b8436c8a23143633fe3e88cec99fb12642db4cfb872e2f1267cc0b10add33066608ced8656287a660c115017232cc03e805d00b2257c6608a070ae632c450180e1003202cc24c8ced0cb223b43fa88bb0a6614dc28b85b90b6a282a676ccc3142d33061ac8a1719da33e443fc6d919811fe63fc887e99f30d646768cb3142e33c467bc9470ff6239c32a4cf5883e33ce39b867499e31f443e58a1b144e33be3938ce499db32cc50b8a230dc23344675c93f19d31fcc475865499cf1c8c5138ce58bfe1ed23d2c5150b9a1e942984cb3942e07943288a1f13de07c44f98cb305d60b9c05c835906f633845118a070dc2337c2c08583140627fc28a83f10b9a14cc3d2cc1f0f4932ce0f289ef03e227cc02d805913f6337405c8ce1140e338c4f585810b06047450189ff0a2a0fc429988b50ff6247465c89f705ce0c04659838a99c70c9c4f74ce18af6337e19389ea99bb07941754b23964623aa66dc5010ee93366280877a8ca319443f88c9099af107c33c4ccd8e6e19da663c3ef0ca51f7e28f8b4a8ca31f7c3288a1f13de07c44f981e5199a32fe06d82ea8fbf331c4f781f113e607a40f7891f11d222dc50b8a03198a280c28a81e50fbe32f429847df8a2a268c4ad808d0b9a173c511805710021f843ef8cbf05ce0fac1bd800913f60b443c84cc7998e281a66ac6e119a717343ce4cd18dc21e7a667c2090cf1333619689ea999315e42ba89ff1926280a663c9ef0ca2287c0f481ef11d222dc50b89a312b6023466389eb0af215d44ff8a0307e2331466480b90a6e14cc665c5cf0a32146c5a24cc98132025c08f8103063227da663c9ef0ca20cb450f4cc58dc60fcc329465191d2285c328865319871b8436c8a2319831f4450d4cbf8a2a14cc65ec0b905d519464f781f113e607a40f788b703ca268c4ad808d00b2257c6588a070ca2)) (q (ReplayFast.packedGroup 6 0x18e22f5c05900ba17ac6768a0b013a026404b85b91a3a287c6808a1b1aee281c28e85f5180e1e546c789ff125227ac4a488bf0aa6155c20980e71aa935de68e8d769b67107c6d5c5530cea36465b588c49a43027404b89a700fa11dc23c83f90889340668e8a1f1a42282c2dc87ad0f9a289c6808a071b221e526a8cc1d1a6a1ee268ecd2114161f2c51385f90fa2286c3d68d1d19da15942dc8dab140e14746d98db513fe140431888db11c224f447188cd12a2167c60a812b1aa136d604e8099012e11c429f812919c536ce2098db314261cb461f8c1c9b67016c4af89a700fa1e6434e843f13de006c193831d03fe27ac65f89f29b5736ac2b387990826282c2fc87b9129a24bc47a8c1d0d02284a6d4cda9127d347602c805d1a3a17ba6d8c35917a936be1c782fe9b5324bc461855297471a8c5d14d51871e0e5c6a84d918c121474495892d125224f44978949119a25346d44d1d9b22287c676805900ba17ac6808d1c9b5b1dbc3ed4dab871e01e402c839713f60d440aa80b50ad136a648e859f0f7204ac1c783371aa12e8e04e80971745364650587d1143618f450b8d910d461a544ff8a1313de1c9428087cb144e17e43da82b51b4f253c3bc8da3922e24526c8c63d142e1f4450d8ced1416159402c805d0b721f2c51385eb0bf2364431d8405134e01f45098c330ace322c6d18a069b231f2c3e8809d012e269c03e84790c7618fc4ff84410ace36445034da587c610146d089fe9b4725341f18405125e27fc44d8da1883e367e280844a9b3b1e5460d852e9a3b0c8468e89f29b37107c69b8d999ae6154a6cbc5f9100136561cb87b69b271cb420f8c510f69194650b86d90ca21952408c81100ed327664e87949a072f4c3ca4ced9416026404b805900ba17ac2f78d0319da047c2dc8c95143e15f42b989ff140e1f2c3e88d91944e17d428e8a1b0a0218c446e88e1125e238c46189510aa6322c20f8d499a92285a6c7c92d125e237468fc5f51a7533b60738d1f144e33b42fc85b90aea281c28e8557117e231c4a488e311b2254431983c3182933b668f8a270bf2039c2dc89eb19da281c28e8557117e252446c8d3a99db27ac2b98cec9b13303c3194d1f8b72347c2b98d779a02287a604c1c11811347e503851d0bea281c0738557117e252446c87cd0c6218cc50d81c10a0227ac2bf89fe96ef18e4598c8e311c11b4602e80590da217ba3f8c6db0f391b4636883a913ee1fc43e78d1e8fe3016402e85f1144615944d3805b12be286c3ee87f1169205442db86d306aa0e346c5831313d51fc62b285b900fa01743f887fb8032054467e47f1934e257c5bd8a130fe21fce5bb8a0e8fe3285c39286db013a025c3ce8939127624fc3fd87f10fe623c448888eb0cea2cc43ba8653082614041f18d5f88e227fa368c6d10aca357c6bb8d7d8e921f226bbc34f00f6016c0f182509ad71b6432a4d6996fa1af23f0c7f10fc1357e368856500f601e402d80590f920d3c1a88d5f02aa005c6c74d5f82a2357a3f0c93b0f391b463d6856500fa017402c85ef0fc21f3c3e48d5f003205442db83570da212626afc07d00f6269c4af8b7b16921d9a3f0c7e113ee347e18a8a1e8fc31eb42b287c90fc21f743a7807b134e0bfc0f0821a8fc301f403d89a712be1f3c18082ff0d161d9c3678b49016a0d5a2b2c5b900f2269c2f987e10aca357c6bb8a1b1a3e287c6b489f71ad6362c3e283011b12043c46d80d50fe20ba449d8d7c9b1f1b3c1284d6b93e60c744f74d698fc2347c50f8d77143635ac6af85650be616e403e80790f8a18942d48d689b1b07c44f74d699446361c6c488db0fe224ec6b44d8b8132025c2c08d649b13026404b86310c6614040e089ff13d615f46b24d87861227ca6c2c1e50ca9360e49f87a09b03070468c8d7f9ae618ca6bec3591ad6288c2dc87a09aab35540904d7b86c61e826bcc0e70aad347e68f85651aee286c3f085f30b72301c19589ff13d615fc68e4d2180ba01642f74d1d862a0cac69089f713d603ec06d8d1c9aef357c3e78d0e9aeb0d643d04d738aa223626b5c5650fc201f403c85dd0c49357e2b2807d00f218aa637cb8f127115966af856518de17cc2dc807d00f218a42d48d6a9ae31dd46b7c9471adb25244874d6b944627dc513807b00f20eec62b89470ff624e46b4c7a106b20d846a84d678f261f5a6b2c0db0251358e22687a09ac311343da4d5f8aca31bc3eb87e10ae634bc671cce313d535761b68d5b8c6635663d08d5797a2236a697c099012e34ba637c7e100fa01e42ee86288acb31bc50d805900ba185c2f785f30b721f2c50f8c0713fe32543f08571013a026404b8127025215946aac53f08e1354e39286748fef1fdc4704d4181aa0bb2680c099012e0c5419589f713d6040c2ba812698df016402e86170f9a17ba5cac10318dd22de0f886548fc3017402c8d010fc2185c2f547e19a56280c2f9805d00b2289c2f585a70b522e5450d88b70fc12fb63678356916f22dc37f807b00b61eb43bf87d10daa287c0f18795049e24a41a887fb071e2fb245bcd4d0e461f4450f880198d61ed23f0ca17144e16e44d1895b011a35043da87b90e460a4c39e873714261f4450f8795125624b43f887f3116e23a446e8633031e01dc40687e110023534349869b141e27fc66283f1171a324c29b826702ca) (ReplayFast.packedGroup 6 0x1ff238dc70f18551c6638c80630e35223e49a888e9b8b0b241cf833e9b8708541834dc180c2017c38e43b7835a06c45c543b5876e02141da4dbf883e36ee3ca8d1b0ab5359e49f88dd0ba6359c3d04d719ae22cca6a4cd010f6d23d66a488f49b4b0a841284d998bce17940324d2b8bfa18dc26685529a43018403183849a0f040c683812708c215aa683c17b038606942b44cc983620ee265cc5010e4a1b6c3ba4c9585d60b9c0c080e099070d845504c7f8a2e31fa48fc91f0f21303601f8c0c96bb145c5ae4bb98d3e19c25a4c2770709287e16182c114f9251e2b985449277277c045492d835a15ba47bccb91a0e3462406c935101923861ec84988da319d462586528ca31e4468385528bd701dc07a88131212209a2b2c52f1776195a204c3a9060d0fee3688a1b11ee284c1fd84090ca217ac2b285dd140614544af805d0f96289c2ff872d1b56357c1ed840e91871f2c51343fb88121b4432885eb0aca1774501851511ee284c2a6809d012e269c03e85b907f627fc20f88c3144e287c2ff8d9891871f2c2b244098aca1f2c20448b987e2112c5dc852e881316e432885650bd6177450186d1143614544af805d144e17fc3cb88e1129a251c641892f12920f8c1ed84091172230c46c85370b06155c319811713d5238647b8a130da2286c3968ce50ca11b463e885658aca286c695865111ee284c2dc86d10b0215f44f589ff083e1f3c51385ff038218cc46e88e1125e238c46189510ab6305462b80e719911b462b28a1b11d6159450d85b90ca223dc69586d10d3e284c511809d013601ec03e87b1125a1e3431e876c925b1b5c37e8a170e6e21bc67246d194461534509893b13fe107c368892d0ce924ee3528d20925b23d4497894d19ca23ae3e78a2691371b843ce46d18e461f3c51385ff1426153404e809b0da234843c689ff0dae107c3ce893f127224bc4a488c311ea251c2ad867918b63054073820313ee0e3c18246d18f9e289c39b8a170d4a257c4d3805d169219242058547019e338a2b2cd2b1446194447b8a130aca01ec03c895f134e325449d87230e4a1cb450b8a270da21f241d9892d127e24bc475889b11ea36945a4854701620c0c6af8db5840619e25d1c2b50ef524b651188f7142624ec396892d144d24ee32888f71446284c2dc8ba313fe107c6da8a0f1b7623cc49e893b0fe218f450b4dbb91ee284c3288ba3185e27fa5d1c5b90ca223dc5098a231a5632545d18a0f0dd636d46af83e3164b194c59288ea9b6b288c37588f7142616e46da86749abf027404b8413083e357a6d2c3e31b4a283c6c5c6eb0ca532565118d2b0ca223dc50985b90b0215f44f589ff0a02107c64a893f125e226c6c3c451008a27ba64ac79d0fe21bac64a8a1687f71a8c23c847707f61112641c09d012e25344a3892f1292230c46c85531a6e104c6414ba38afa2e8a6aac92f117214ba600c6eb1801353660f852e9a2f24bc45c4c0187e22dee2978b25117123de32188f68fc31dd43f08910943f286c51385ff1a6d23de32885eb0b72285c47b86950d321a7450789ef143627fc36c8a1f0bba280c28a8c8096e72eec3294a1f8db2288c2dc879d127e2504497891711d6245432a822519b123de3cc86510bd615945bd863b141e21fc47b83c70bd617745018099012e1eb408f8d1713d523de2dc863b141e288c50b8cc3196633ac3ce48ed925e23aa328ca070aca194450f85eb180215bc47b857b13d635542ee8a0300f201644af807d00ba16e46a68c5f16e6038431f83e1141e23b46384d4d8aca281c3288a1f180215bc47b857b13d6257c4d38b49021236ea5b9c56f0af627ac501807900b2257c03e805d18be12640708c7116e6283c476ccb11966195c4768917117614dc06189f31a5b0dec1744b7b80fa01745bd864318bd30065038651143e23dc2bb89ff1aaa269c03e841307be11046a686430c76286c50b8a0f0a0232c436c844b1802194a47bc651143e35543e58a070aca17ac2b488f71aaa177469789eb1a5a1eb4174831f13e523de5138565140e194450f8d550ace104c4fb83990fa2286c3cc868111ee1fcc5098d019a02253a6aacd5513ee361c6958651143e35546c58dbd93d636ee18989f69b731b4c2db4db783ba19326aaca070ca2287c2b2805900ba17c42b98b8b0ace04246aa8a270bd6281c2b2856700f201644af89a700fa0174368815316920f7c67e4d558f6215cc4d3807d16f61e643ec86a51aa936d6637879c981324bc44d4651940e19446044d6782ce18ca694c7371a7130266048d668ca31944694486d910221b26a4c92f129a1eda64ac63d141d19465038651143615946a4856f0ad232546a6c6810d12353264ac9a700fa32542bc8d5587be11026a4ca0702063252680cb6b0ce930263288a1b0f9a30225b9c95f134e2dca62fc019016a33f2604ca230f2a24ac49e893b125b16e45f08d548ca31944680857113fe14042ba89eb0b721e54604892c91ef1fcc3db48e98da60d5a3f9c72d0e4e3522328cd291a02159462f8795125624c449e891711d223dc4af89a71b6a15bc0848b490ca21fca6daca130826158c44f867898bf15946da810318be0c0a6dacd010f2615942c684370ade04245bd4d8f8dd6324a6bbc3f10a6d355636889fa9a3b0e3c3db4d018aca15a464a81031a5133b628088bf8382))) (q (q (ReplayFast.packedGroup 6 0x2b8243dca0b002a0044009887a9c870fdc004888c9c830b0c43a4e3f90be23f463e86bc9c7b155c0c9887502760b143f3882e84d71b941354e3b931e38e643a894a9c6f00e4269842b0012225271ac5cb1c670fcc2974e3194da17d45354e2f958217d455f4e2d964e206c0634e2b8a3a155a714c3290642291a712ce251c4f17e42ff8ad09c4b2b7c2fa8aec9c47090c36a4e218b7e2ba270fc61f0c4200524f3c4e309da11da4f1c4ff09f22d02231c46308d21e324efc90913b70c5448e49d781da156a4e9c9d314920cb451649d386360c6451449cf95161b8454349cb8b7e2bb24e3c041007a15aa4e1ca3f147632e451849bf835e0442288c4e30a2126ee2768444936f16fc5724997932e26ce1cb87b8934b26944d7cb0b0dc22be24d5c7250d75269e0d58152934b194c57c487f90fe283a4cfc6e10ca5266e1b08cd0932f315c53e49938ca622c24b9c973160a1b84579498f873e1ee2313c501008a1142016c0850c5500ae016802b05d5188e31380870c45262e041807f0c55261e0d7810e930706bc089497f83ba0b9a026c097009925ee4bb8a49062628a24bbc327062228b24b9c6db0dd62bc24b7c6490c9600724b5c9630bde15024b1c547030615024afc1090601257606d812292af005c4ab495980c2054a493c1db124d255e06a894985d60ba413c81fe927b15f449bc69d0f31116e2bf87990206341c5c8812508b6151a49ac57d125f1a8c3cc492784de07f2492c1ef0ca9248e31a89150ef500764c9801c924325fc493491f92f6249248ec96f1245245e4cd89209213265c48f48e3933e247246bc98f122d23464bb8908919b25ac47148cb92c6235a463c98b11a122c64c388cc914f259c46548a392e6231a43dc9831161022e4af88a6807725744514029805200ea018c9590061007e00f887a809b00a4026404980520122025c0290095011e0478033008d005600a808a8027004c04540118022022a00ec9db0039249e4e3801c924b270c00e4923936e0072490c9e30039247e4ef801c923b279c00e491793ae0072484c9bf0039238e4d9801c91af26ac00e48d193a60072466c9cf0039232e4d7801c918f26ec00e48b193960072453c9a70039228e4d2801c8103020400e407f80fe0072020c041003900fe01f801c807700ec00e40318062007243dc9570039020e041801c807b00f400e405790f6015a004c87b0011211e43d8846905321ec414482190f6208203bc8d700ed1fae46b87ea900f242440347ed92121fb23f4c9090fd1220e48488b0910324244534837924e20da3f3c9270fcd210e4938842903b249c40e47ff924e1ffa43cc9371145215649b8854908324dc420481b926e206a429c93510a5208e49a8822907724bc41d43d5925e0f5243ac93d123d21a649e88cc90cf24f443a48659292247242fc9491195075e44081d6833b22040ce485d910221e240ac8e3102905c6471817090b7238c468483d91c6231a14ac917052909ae48b826a8f2324943c8483b92421e4241cc9230f210f5644183d485a7219c169483790ca0b4a41ac86905a50a5642f82949067217414a426b90b609aa0ebc83d03ad067641d819c902b20e40ce4813906e06720b8c83502e1202e419817080ef205403b4807902601da02bc80b00ad201640280568fdb201c02b40098fda00223f5c7eb00111fa63f480088fcf1f9c0044b6d806a2db2595c037165534be3928c2e970701045c142b781260ada064c023019107d601281f481eb00d407a4211806e0842214c039085110b601c842c885700e421543f7804e0fda5c3c027170d0fd601383f4808f00840234503812a140a063c023018d31de3518d3c98eb15ec6974c33808230ca017c02f18ed144e0178c748a23027428844458082111221fc041087d110e020844288830104220440d805e1032026c03b0099143e04e85128a1b027428642bf813a143a06fc02b01bd038601580e081c700ac07142bb81360aea15ec09b0579071604d82be813302640e24049807601220e3c099038d012e01d804a971309645c4410d807a0432087c03d021d044601e8110843300fc10c4113807a044a072c02b01c9070e04c81c2843b00fc10e421b807e086a207c02f081d102e017840a882300bc20841ff805a07fa100c02d040107f601681fc9bdb00ac6f648e1896a23821c4c02f071138760c285f11c37018c1c64e199ade1eda70bc4490ee9385624984f29207245c48146cb8d9616d2435c92f10d5384e3048ac091ff24f447f4e1183560d42707c7010e060192706c247069d203640680769c1709cc1284e098ba60dd43d04e078c0a1ee2404c05711ae2022702c51d0aa5380e63489129c031b6c3cf4dff8b7e2b0248ac915122e237a6fec89d08a137ee5e888c09bf3322c22687f08fc71f8c004488b91ae222a6fbc5b90b5d37d62df87f09be7015c1fa88051113249c4444df1915a221e49b88869bdf1b645634ded816605d40714deb83be0d3a6f4c63d0c8209441a74de79ade1dda6f2c5bf0f39378e0768a329bc32e7468c4ddf889a1e7a6eec26f069d376e10686769bb317e46ebc7370f692cf62818b3d00ed3756126834e9ba71b6c5634dd18be6159a6e7c6170f912eb65d687949b9b0f8c27a84709adb1dd4478cd6d11e1372e28e8ac09b931ddc3cf8dc797a22442615c077101a) (ReplayFast.packedGroup 6 0x33c2a08f7b14e21cdc53983db0c9623327bdc6990f313de632b8f77844219da112c22507913dd60978f738f361f626d3c5d306ce1e82158c2b10ef5353e46e8d671cea327a08bcc4f1a2e3a9408b8ce693c730643758d4f0ca9116e6ab879c825f3d7c53d8a4714f23dac3e88a75072e0ad409785f30bfe29ac4f18a670a02116c6d387b688b71f4453a845b14f5278e2bb8567082610dc538872d0f6e25346998c1c902b3bc4515412f948e0ad41cb87b9129e368c09785010ef2116e393872d14e6190c538412f8622298c1cb82b50f72254c3fc83271456253c6d1894b10ce253469988ed12a227c44d8896914ce24dc7788a7114de1cb47b68d511d3a306468287790442081c37784f90cae0f3422d8a69025e06ec1e4835f193e3a445a582d1107504be27c820713c639f41af812f05a20cfa22dca6713e226c44f989690a4e116c1fa8a6b110a20345a581bb026603bc40a4f718af23a027b7c6ef0eed3db610286769ed73d7c7148a769ed30f6425a840a9ecf16c47b2ce470a913d8e34f87d89ec33bcc6bd4f5f92ce3d7618e8a609eb7107c22547ff8ffe20127acc5dd0a813cee79d844a9eaf18c40c886389eab13fc25787749ea7145c2974f51882e3d127a7c1bf02da18ca7a5c5710a813ce62ba85449dff17742a24ef18b0624ba623c4b10ee9259e7848c47063a259c52785cd1af624e45d883970f7230542f98f3892cf0c74623879b1e120cc41cb8eff1e96296c1c389670f720c7c5148ef11e6d259e529896713de0d8c161894d129621ac5e88867063e35ec3cf833f067a28a42dc86d7025608ac2c085450a821e6405c80d90f160b8c0f2827f00ca3d3625a85b49e973d2c3db87270e5a29643218a569e970d8c4a58bd10f3e1b6c3758a590c7a29527a4c50114993d1e3a0841d1a0230c27a2c51f0aa53d0e2df8f419af6355c3184f3f8b7e35ea79ec09513c53cee2a888969e6b1a543cc4c479e120c7452f8c47149e3cd42f985ff1e73294418f8a291db23cde1848a489e6b0e5c3e88a5b05861ee44a68f3514a6145c41d4f35872e1ee418f8a29129a3ccc528857b0612292476c81031e6a18640268125024e05ec0e14f358b06040c75d856b14ae104c6a84f3385863a8a623cf09063a297c1988c470be617e42ff8a5314a217742b98b8b0b6215140d380b51c8e03640a94c47863a3c2452f83970fa2296c16187b9129a252c4a88c4f16620c7c51485811e66294c1848a491e6a01345268501188e29447418e73020615ac1db8f189e6b27bc22d8a510a3a21d2799c31f14521604161835b072e252c433833f025617742da85b10a8a15041ec84e9019e2384798c64b114d3cbe28a85529e5b224421449378b0624da795c1030af6049a794c7a90b5d2cb62bb8b2c988f14742ab863701ce311a793c85f11b13c961858a909e47269c2da4f21809a04a2787cf0f0b5d3c7e18e8a5c9e3b10ec4844f1b9df60cfa789c5c11e253c6627686289e2f140469b81690c6d3c5627e86dd0ee93c4e098859e889f01142274f11835602da787c1ab0b6912a631b84a90c653c3610982fe9c8f05d405980de806700e40198e4713793c2e7498b269e130c747148a5c86cb0d943cf825d06793c1e37b89249e0b034c0c34f0393e6004400a801311993c0608b86329bff17346ff4eff8b7e17e46bd8efd889a1ee24d0c4871152015c4d080089df7064c054813c9df3066c2fe8b2691a71fb44694ef78026229a77ac01312113b9e5478ee714813bce4a18b310c6539d62e88e749de317cc2ff8e8314a13bbe591879e9ddb028429085569dd71cdc57f4ee989ee18da773c5f30bfe3a0c56d4ee5880a19c2771c4050a813b8629080a90aad3b7e418813c9dbb063c3194edb9056327a76cc57b1d013b5e28d80bf0a613b565b5883897e718445f94ed389b6154a628c61118a230c2756c6031d593b2e4068ecb164d3b4653a872d14e13b3e539872714e93b36209844a9d97327c1f487e29d9321e45934ec78bfe3a92762c5190a361f8a761c80d164e20443f38c9f1d260fa2760c51515bd3afe1c88a929d7b04f419f4ebb82063ada75cceb5042a15bc30a8ea09d6f15e421b856a9d6b085421e8ea09d670fc42994eb1825616c2757c80d164e327c74983f30a6d0fa628c83e90a5d3ab6601863098eb27dc4f58c75140d3aae3938ad69d532bcc3938af09d4f146441d4ea58a2a155a751c51510753a8600a8011007d3a7e02284529d3b1bb427f87749d3707c432d480f82be0a344074e9989d2238274bc5c31c653a5642e89529d27173c2e588029aab0fc46aa4e918a32146c5a54e8f8b9639d2746cd37147d3a2e29287e69d13140439387749d0f28444e88b409d0b11243184e838aea3a0608185689cff148c43a4e7d840e08145944e7b89ea18c273cc5750a8139de2de8e7589f618c2739c103060139c644788849cdf0ad43bc4e6d960a140455a4e6b8d2a1a7c72b850115f939a628a8e389ccf30d42974e65966218c2731c72d182234da730cd731a6d397e28a8d929cbb2e743da4e5b8b7614c272cc4f71681395e34a86a31565395639b88751ca7252c3da4e51957a393e15a8cd887430e8c1d08b40855f0b2471c426b83de0d74157823304d5393607383009c9704e45a24e498fc6209407a4e478a021142722c095012218da505cad30bea)) (q (ReplayFast.packedGroup 6 0x429627f85cb20e1428e0df85cf0c6542860d6810ea13f060406f509d8e4a29ca7becf7d148d426e234802e9f730acc5a04f45879a3d12005c00b1f713e7e0058f9e97b7002c5ed4be580162f9275ac00b1d693a860058ea09d73002c75c4081801602024c5c00b131501fe005807e807b002c01e40838016020a01fc00b007d271e00589c68083002c0204d998016366238dc00b0e35383e0058e0e992b002c64a471380161c4a5a9c00b16a52de60058b7880cb002c0324b3980162ce25a8c00b16a1382644283f69be706140bc835287a32f4443a879d1c120f442e885cd1be54266261840aa12f232c19388a69953107c6548d52a12b18243da5001a0021e52849c57f01bd42462bf8120a117002c845508f896a125a846cff11211422e2b989c6a1130cac465508782ee054a842cc6b0f71420e12a827ea10309bc127507f8e52204283ec17902a941ee19388caa0f307fc176507783fe0b9a83ac00b007a00fc181891d01162ce41c182e901ae0c4c46550738c260e743de50718bfe18c2837c36d0f4d13f61f983eb09f941ae32a892520d541b60f7906b83d22d1260dcc1b0a6541a637b836f0f3d419e0d3810ea0cb24fc5975063883e418628e85f50aa5417e220856e8c1703ac3058ea49cb7030c28b8e5aa0bb042c183505b8336007282ccc4f1d8d415628e9054a0af1cdc3db489f81ce227a82ac6090aad414e5e88d74a0a3039c1c78300a09f0e745a0504d8c121ee2825c51d0bea155a0c8c5cd0fe9063e28a855880571d6c30d87c8801f063c0c887b8801b1dfc3e4400b801a003c00588a7001a002c007802b1ff94126151821aa08f1c948215045854a086a821c2b506da3722820c21b060d21264248210a07f0b3428d8874a07b18e42678502a0770dec17650398b8a1e8281bc5170b8a14c281ac94d18b540ce5d88c5aa0630ad4817c5010ef140b61d5834ea0571d243ee50298aea151a813c5cd1909409612583568fff1ffc0235023854e0eea810c24b07560d5a80fc25106a94076308841b0aa5406e39387b6a0330684089501787d61f9a80ac5f51a31404e2fe8ee8a02324fc642500f8e7a2032806c29d04a1346e68d8558a01717e43dc859f071e04ac1a850098baa1e72803c4d7200b0f3c2424edd8c023b72801c0f30aad400643289289fff1c945e34ffd863a2332703c3a31c0d3fee0b7816b19cd3fe62bc85689fef0d843cf4ff58bea34da7f9c29104ce2d027f8c32111993fbe2ee85489fdb039c0da811e907f3a4441f81f49fd704a4092810103853fa618f88ca9fcf17346bd4fe5825204940d081c29b3714546cd4fe3981e34da7f0c1c119323f7e61a86329fbb0fc40f885649fb707041b686391aae1e9a7ecc943166234ea22dc45b1a6d3f5e33c80eb1cf93f561f983eb16893f4e43289389fa306d43194fcf89d216d27e6c1a503853f2e2ff89969f931bdc1b787a69f8f07cc32a4fc581b60ba27e1c06100be1c7a7e0c5591f7f364433c4c3d987a11427dec6a508f13eee212842716513ee61c0838300c93ede47986769f6b0d4413883569f670a240e8823c9c170d441aa829f1c153e6e7cd86529f6334147d7cbff12213eb663d8d6f1a093de618182ff01620e9c0874e1787520d3a6d7c4a107e92d0e7bc865293c70b1441d44fd83da2d0a1dfc54d0cf2080c1b9c2ff06060ec408742f7840636ba143c3730dee1e7a130c2c510e9066e375872d13c61edc0cd867511e634cc5e889130f3e0efc3bb419b8e5a278c3db8287071e1ed4375803904c213640cd8913122223b46998bd10caa194c6108c190f3a1e7c1e68203095a05bc13284fd1c2e2244214854f05ed385e256820303960e3c44387e307ea146c17bc83b05ee0bfc4fa44fd807213f20cdc72d13c61ed426c826100721edc143819b0dd63dd43ba87ef112a385c3298b5f128218b43ce4e1789b20f342ff842893c71cb4375894d1296253c4768d3317a2368c32a8653184230644f1879d0f3e3dd413281cb095a05bc4048845165e07d2130c72d0dd609843da894d129e23b46d18e170ca5098620f84130e5a17cc1308f75140a244c4768bf91b1e28043ca8a1d1f5715cc2b342618e5a1bac7d5877704c230844738b5f176225043db83bf0f3d3eae01c872d0dd6244c488890f11da2f445d886550ca630843ce879f0f6e09941f7816f050e13f64018fa284c300e439686eb0eea1ddc27e84490ca6239c5af8bb112821edc3ce879f050e3e8c0b7826110050a1e39686eb051e0a1c60c8fa991e21dda7d3c1a702193e96322864711ad3e8e26c819b164d2f962a28547030a2f927d0c4011e953e7e0098015007918363068c309f3b15ac2768c329f370f8c2a04f998c1a1ed27cbc5170b3d3e5605880de81930c7c0644f9390ee253419e86b70f6d3e464a68c4f1d493e3e4158efa9f1b24e442f859c9f1721744a24f89977e1e427c3c515149d3e1622c83d708153e0e0f88d6a9f031ed4645872d15f53dfe6578c2919153de65af88389eeb0254049877897b71c545ed4f6b807200d42ac4f5f80ae22ca74dc3f30dda3a6a097cf5f14f6291c0978f6b1eea3de42f985ff14d60c9c5158ed91efb0c445314f79872e291c3dc894d129623b46998bd117c216e42e68a69064e28ac2c0854107c63df47bd8a710f321a7c7bc8a6e9efb28ac2dc85810a8a) (ReplayFast.packedGroup 6 0x1e7202dc059141e18ec31e869f00b61b5c3e88a230e3e022c5038573140617343ce8939176223ac02e807d00b2283c31e863f0932285c31d8a1307f61cdc1e3408b80b2283c31d863d142e284c20f87cf144e1cdc6808ce480b7027404d807b00fa1e343e7876c80b31c7c1fd807b00f201f402e864f00b601644fd887f0c96192404580d501623c0c4f790cf061627da02cc05b00b2286c327871f013a025c02e8a0321f21fcc4ff85770d4a33023f9ccb10fe5230e28a8db28fe7016c509805914361c7c3f98a071a26145420f88c30e461d246868daa9187027404d878d0dae1bfc64085cd14451fce02c8a1b0e3e027404d857b13d61fcc461878d0dae1bfc8768a229187016450d83fb0e461d243668a27191e1f4451185cd0382304a3f9c0591436285c66190ed1969016e02c8a1b0c9e1c7c1fd807d00ba190c3228699142e32cc655805b0932330c51387230caa239c5d883c7991e1ed202dc09d0136016c02e8cba80b3193c38f83fb00ba01644f983c718ea338487387f31406152443f80d50c96192404547f3878e31d43f98a230dd6284c67088c313fd3386327871f013a025c02e857d21f232c4660cd2307be11ca658c7970e3d1fce1e38a0718ea284c327871f013a025c02e87970f96289c3f985ff1a9625346998c1d185e104c4ff857d21f211ca63ac3c7140e01644f9864f0e3e016c3218647142e21fc83c8359198231d45af894119a232321e3c71f19c227ba02cc71f00b231d432183c71962363432b4c75942e32cc6b543c7940e284c02c8649078e27fc20f8d5f14461bac63a4d5f8f96289c3f98c1d194317fc61f4c75916e27ba1e3c64f0e3e15f465040598c9e1c7c1fd805d00b227ec5018c7513fe15dc2c18a0713d6030c1e386430c9232863cb8d2298eb01741fd871f0c9e01644fd8a0311de2e845df83f118ea27ac2bd8a070fea14042e6844b1446107c50986430f96330263ac05d07f61c7c327805913f6280c1f888ef1742140474f89ee93f715f4873854880b323bc5d08bbf05aa193c38f805910fe190c50989fb13fe31d42b98581140e27ac20f85011b0d31d602c82d513f627fc05c8a0301ca0fc42bd8ca10a6527ee2c1857d01c91c7e1fd805d0e3e280c2a083db18ea102c49e83fb0e3e280c2a083db0a8a01ec03c807d13f6192c04580cf01aa27ac18f8f0293f731d450789fb1436284c1fd871f140615041f18a170db21c946af8a270f96288c4cf8bff12223ef26afc9fb14361c9463a8a0f0db20fec6af8c8b129e368c7decd0513dd31d64fd8c75143527ee1fd871f1406150404e809b00f601f43e78fbd141e18ec31e865f0cc627ea7dec3fb0e3e280c2a083db00ba193c2058dd18d4a1e624fdc76d0f191c7e1fd809d012e01f402e85271ba2283c87c89fb14361f443e78fbd1446289c4ff85cd1abe1c7c5098b5921d6281c3708a170c96192404584410ad6042407e89f713d6315c66fc1c11b111c7e5118a0f013a026c02d805d0c861a6450b871f19861e343ce87231ac127ee6e88a0f13f6337c4ff83f10ca62d7c4a088c31426190c50b90ef0fe6289c3e58a231b7b17343f848c3a1da43bc511872d1185337e4fd805d0a4e374487c8a0f07f6027404b805b08f211c4340841307be27bc5098dbd144e1f2c51185cd21f623cc33a8725142e192c04581ff19be2d7c4a087a720de43d266fc9ef141e22dc4f98949019a337a87dcbff17a2195445b87a703ca43d26decd5f1b7a2dac4a78d4aa1f30f6c2074dbd813a025c23c84710d02104c60e8a129abf01ec03c807d00ba17cc2ff8a070ace15a42fc8c8f07be21ec24c85b10c9602d404549fb9ba2283c29383fb00f601e403e805d0dd61b645118a170f96190c3258649144e284c045840f0fe6357c60e8b6b129e36544fd87b50be617e45b0887a9abf104c6af8a070ad6042407e8dbc9ba318f450b863b142618fc04e809b012e01ec03e8c7514361f443e7869f1446289c3b6878d0e6e1b5c33185cd1f7a1e742208939176233943da8dd1140d43de0a885b498eb1e6431d8a130c7a285c39286a313fe27bc15a85010ef2244c69986771a5e0c9c1048c74a1eb32dc4f950f399721734878c91117a21fc2877c50107e21dd47d78652a1db1734875c3f1164943a65988d36a1cf0f6c20550e597fe2302871c3db2131438628e8e3920992fc65d88bf085a71fa416950df964e0dbc40150dd8252049c0588112a1b7140c31b50d981b6151286bc36114f943561bd834ea1a71b6435d50d194fa2aa46948aa0a19f0c0c8248300a1930bac17381812191433617390cb86ee0de403250c984fa0192863c3ab0eba1f227ebcb8f0aa22cec2a9855b0e82147c2908fd6a18b161c0248472a187216c4a850c18db2324a85fc63d0c862a1c0cd8a88a17b18640a685b0a17715cc2a050b9898a06140324e8b8a463a2a85bc8690b3a3e5c3dc84d7032a028c0af8293100e204441887e702760b3c43a50b58bf21e5449589291266365c6ce886917622cc41f983f11f2e1ee47568631032a0a4c59e4cc78dea331a859ce750c6218cc27b8167168142c64fb80130022005448e50af8c7e190448e465b804e009432d50ada07e0b2c3f346f980ae241437c50ab81aa03740aa4fcf9f9e16c2854c0c5214630d46734881890e220441850a793d6004c00a80111195)))) (q (q (q (ReplayFast.packedGroup 6 0x47763ca8a8ea3b702c408651d987560d3c15087c89c2306c47084f3b9e7615628ebd0ad1009475600b8303016225228e9c7bd23a334d433b4d878e5a361c60c51cf8bb616d28e6c3990f793dbe1598f6ea39701640098011002a228a8e3d1c70da9472607a80c7103620928e3c64b238b0a7c12751c383060ba28e0cb6b129e46fe3968ce49b2717fc6c94d91883e34bc6c8855a9e2306bc78851bd89ce0f7424b51bb82120c1a8dcc019021d42d63b087c89b2f365c2dd85170e5a42d28afc1a722bd46de36d8a72a36b06c48d9c1a90b6146c60a48354a35f10cc2b351ad8e6e29ca629c51518a546ae53b831514c546a61d883af1e05469e104820d03e9469623486aca347041c03f51a1927e345c3fa519f835a02da8cec5cd0bfe2d6428a894d1296254468b8c4f17a22cc43fa8ce70aa61e743d0907107e605ac21386f700f90bee1cf82c905f5466e07c807ea333368c3bb5197825e29926a1cd430f3946560cd8a74a32702bc09d51918aee323a8c7cd95089a3fda8c6cbb11b291b461f886d0a3171c8c1b34d6190ea252c3df43679ac2226a141c3e300b505c62e6889b1282240c5c08b7f1272217c6d1893f11da250c3708079198a19543ba877707d6073412d84f905063cf4593885510f23b143f18b89090a04e405e8f1306ce18bc0b8518989da30328c3c7370da146167fb9183889a26ca8c0c73711e9242e5d8885f0f721ed42ce829309ae242a8bfc9b314c945f620f86d0a2f70b248b7517994ca0b2453151778f9e29d28bac4b7093145ce2fa8630a2e314548b7cfd30f3945b6525830b14f945ae54e81f1149545a6184831d1491459e0d683b2a2cb16dc2d7817902a5458e02f85f0a2c32a8c3758a9ca2bf02d40a9515d94c6456e1898a2aa2b32acc6cfc3f11b3d455e53a8a691b1e299a8aac05900223e7a897d12f14e1427653a909d14e12d1e28c81ed168d454e124834ea2a3180473e514fa29a16dc2d78179097a17c28a6c4df09660afa8a5c3890b6e16bc0bc84c10be13b5676a8d529fbf07047ef8c96a29306041c6514786ae077c10d51458a2a107c1f885011e7632228a1c2a70ecd450602c8013002a004448b513f88ea11dc25d840ea27b0c7c521513b863a294289cc2a51d4144de0858568a26b0c7c51a4ea180b23a8270fc0590c42387c0098011216244ce01f803d060d44c66ff879ca25f0c7c51d4e3d9ed638f24b3c2d512cd1d963728fc68ec701640ba80648bdb1d8c04487648bd317a403085ec9c7b3b8471e512d8f6204ba895c6eb1b9141b6012906c89fb009427e4fbb80723eea871c2d5025d259e3d889669cfb00dc73e4e8793123a1a71bc3d31c6d3e8e01c8fa29b5f0f3c6d74c8f89ce323a331c66321c542060ed90809f4f02d47d34fa58c863e92894c0590026004400a88c6a0cf02d48334c0d80b23032750c0131d41449e5668b171d8e2b72892c5fd0aa5448e05c82e8a243005c0fc8c94a23f107c2258b3b112d2d3e0dd8b4ea23b303c83843a19b4e0e8288dc5f90b7e18c288ccbb70fe9380e70187749adb14043928d6d1a5d445e59d890f1cdd44567018e4ea2270ea417f5111973a3052887c1030605443600b80de9e171cc4785510b992a268c884c017219d350e6a18938a20f0d8c3cf5105864a3c0a64ec5bf1939440e28a8c00a203368c5d150ff86423c0a87ec1db03fd43ee1bd87ae985730ac02350f58afe1512878c0db0a9140d65ff86529faf005c0ec8c949f7b0fc42e680789f73072c32a4b5796ae08427afc0b906b20ba2774c6d90eed3b4e43a88c0851f1edc14786769b6336c43ca4e1983ca34226dacd331b69363600c80de9b0f34d43de4d5f9ac61eda6a5c5811ef5348e4068d13873a3052687c4b1095618e2686c6031dd134063028ce3873a1ee2670c5f90f69330e3708cd10caa0d64660c1e505cd32ee0ec81fe996b1bbc64f48f58732082447a867699671c9c70c8d04996316fc4378cab8bf2315a647c3dd088132362e68be098eb313c81a4c138a3a18246444bf38f7206642ab4bad8a2a36725bdc3710baf175c3d04b258baa0fb42974a27855a3ee2511c6f305661dda50dc3a90601285e20f8fd7112d284e18183ba941f03ac309855689bb13747694a078aa22ec45f94a0387361d0c3db49ff990a27ee60f903693ef17147a944cf899e13743ba49f3892a16ba4f7c39b073a403a4f5c6d91a11268e17580b11929256e0dc863291d70f7c22047738ee60f2243fc3df088921ee181830103c241223f9c7250db21b423b6c79516de195a38fcbad1a5d0fee3ca892b17a22f821e3c15106a906de5db8c9082d31b8432a409d8dea1e7204dc541012f1524067858a80b30164687408d82ca01f67af850280f722b428140798dd62c9202ec5cd00b5016602c89ff0e3e160c671405b8db62dea02cc05d00fa0164507863d0c7e126450b863b14260fec03d807900b6286c0468a27012e17cc3e585af144621ec65c85bf21e1025e0468a2700b6286c02c8a0f0c76284c31e8a170e3e32342808cb9122624646998b311a5e18c450385cd0ae6280a046c05b1436140402c8a0f0c76284c31e8a170e4a017403e863f09321c7c1fd89a3011a256c64787b51e8e25344a789511a66368c5988d2f199a3c543ba87790c6218dc50386df050a05a42bd880313d606dc593408b8b8a) (ReplayFast.packedGroup 6 0x195c4cf930394e607c452c52e7957a2c5c56f8b03083e2694872855aa4734b9c7e783490f5e48e432583e326064c242f9838f0f7225344768bf90f5e0f8c325930b8f2a2c1c57a899f162548e696192e71f9e0d243d7930302920d3400d8017071e0f8c2d784890926102c032869b247207dc9698e2918532c1c57a8aff1626415c614899ea6132c5458b879516de2692983d3050f6d4be697c93050eda3bae7758b06a60b2bc439b8aeea6073f3c0a480870036186c59a848909ce102c234846b0ace0ea403281c30a8a4374723930183ee4332973d2c300364b9c352869f08194b9e320838925cd4bf687d87d6a5f31edc4a688ed17f2195c3ca8af4a5cf16d42d783490c361ebc3eb52d3962a29841928a7aa587190496986471f9e0d243d78149069a4b0c1f192f90be6185432592fd08024b9a97fc20924594bf67c092e395764b8c5874f8192e6461c97d8f81129a23b4699865315e22b4c5778d2f15614bee55e8b0b160626947d78cb8a30f25cc5888afd160a2bcc56c92d7230d4be67e7834902920d342d7848925cf01940ee92e6a5ef297c548830b14f14bce97492f325eb2c5c2ff8adca5e74bac978d2ed03364bbe2ff8ad2a5db17fc56a52eb94c229ec1858a92a5d32c442ff8ad8a5cf022415e827ea5a7190496952e594ae0c9c51d52e3962e2b745848b0125c3470469752df95b24b765888afd160a4b5c96dc7371b554b665888afd245a2c124e1c9c314794b5e57e841f156d4b4e961838925a54b56578922d15dd4b4e2da83490f5e1f62968cb17161248b458052cfa59e2b7a02ec05d16194b3e0c88ace80bb2c1c02e8acaa59b17346ce52cb8bfe2b6a964ca5b161a0c9453a52c7863e28e2962cad315b232bc56b52c38c82186c96180171f9e0d341a481490b5e12240ee9238a5874b0c2449222a58716cc960c3490f5d4afe53f8a8d151632e454452bd92561e54547830d14814aee1bf8064a5731cb43938fa5118d4ade8a0905ba0b622c28d8d0cb23614ad60d380b502254ace36c8b42a56318ec2b5856909da23aa957c2070e7619da936c01324d94ab65c68b479dae14dc5a3852ea5573f3c47085b4a5531fd4297851715a14a9e16888648eb31d643e4527d87c649f2952c0b902511ffe0df81c10ffd4a8e06d90289c9704c472552a1871211ca94dc62125354a7e323864512394a7692a8ba8a537187c7504d4d87e2353294ccf830db23ec294bc1ab06ae384413882509c3f1a3c30f87c51c3e49be10b926e9f3f004410b91ba8d1f3e7c00b92690d1e0ebc1d892608d1f49a43e4868f23753e7e7cf87c92496370c93a856ea52b00fc1834f9f875e0ec43e186471f3e19140414f9f9f3e4972949c941165d4a461b19107251f3e2c19f528d993e4a2e415813aa50f4a1c1ab52898b76325a943c29d060d4a161b18e00a35f15c48d75283875e0ec400a52818a8e258c06f527f8a9204742a0527d8b721502939d2690c4249ca93dc5bb1fbd49e61d88105060d49de1d880ff060949d621d8040a497042c9255273a4d2187c008526f860e46ec92a505d87624172935d26b24dd49c64498804a4df06c427882a724db004400a88e2a4d713c40d882a7002549a6084856e9087210c40252678c42042c347856ea4cb0d8436d9263856a3722930c43b087a0044020525f802a00440098920a4bb4824340856ea3331b6c8cc4eb5842e3ad42b7525b8eae1d547cf5259a2aa0ebc89c87c8a4af2ac455d8cd11569495632386450079325664a925381c2017c0ff525197a23792927c217249b0ebc17f524b8ebe1d848aa5249823e05cc0e1524787521f22922cc110c69490e28a8650a4831b540f1824ea01f1cfc807523f8e6e36ca68dc5151a361e5291ec0d705d148ee2e285a2a4730224043806502aa124c91b82bd0e3209fa91bc78b0f0609fa91ac5b10b5e05242478064a4670df47065231865628f2733c5bb07e2399c8b9522f875e42d2916c737187e33328c6d18d127148ae0248470a4532944913c327146948961aa81a902a9488e3d7922186fe0df4032521f88fa2d0290ec3991505486e3758de4a43333443708d68a42f0ca4528521582aa01940d4837d242709141a74bb3976636528e2c34d238948461758b18a41f1d2c3a680109e631924798520d819e43d285cc5bb15d1016602c90b8a193016486450cd80b24332862c0592189002e02c800a9f3f01647cf4bdb80b22f6a5f2c05917c93ad602c8eb49d73016475c401380b2004a008c0590021005602c80149a0f01646834d9980b2366238dc0590e35383e02c8e0e8e2701643894b5380b22d4a5c1c05917052de602c8b7880930164024404b80b2012a032c05900c92ce602c8b3896a301645a8507d86aa0d3c0d4907ca4172bac8268b16a41301647508011002a004c0208690a40f01642ef85db00c9481606d817f82fe15128fbc0db23ed04b6402812d1021480e32386451211480631f91ff8c82242277ac059002a3bd249dc0590c36187449d51fd8dc243aa8fdc4c3098a15228fcc3991621432e02c90caa3ef3f1417591f584f247ce0c2838aa3e309f4177c27b05dd47be3188f4f00f947b60dd86011de547ae3228647114d47a602c869d08e611bc2c18048a3cf159c2b7857902193bde02c80151ded47966e38774a3c713ac8f0c5b7175216bc8efc17922bd)) (q (ReplayFast.packedGroup 6 0x1f149efc5af0b623da49619344a7bb30a497c93db236a02249eb83db1ed2020423484590a8a4b0c05885b117221f1431553db87124d4c9eb93d90b5e13c487c8063238d4f661c489590b694f5e1538e23238d4f4647185f327a14f5669a90569f534e3415a87250db63ea29e9c909210a238a9e8c7b918d624229e7c01109d243da9e6cb61274a16ba942caa5160e2c4c586928514ed4ed655a8a5915f62b5c9da8a3ca7972c245488b011a52297a9e4c7a10b9a2b1c7008ac8a78f0b0c94853c58ade159c2bd8fa6a76f2b2c58393b716254f0e28a923ea1a32a7c8688a4a9d9f3b3c53d539b8ad24e6c2b353c1953e1cb455153bf954a2c544b38a76a5f3197c97c53bd954a29dc161833ea7770354069838704fe01929dccb0b157a2c4456f8b03083e14543928daaa76f2ae457f90f316194ed620f844ea767268c18153b1962a2c1c55c8adb15fe415c20f8d3519e54ebe55086db15454eb658586db1621349e1618d26a75329d45388a6714e643cc53453a7825e2aa29cbc08907654be697c939718524aac0a893a50b5e0d243d791b507c64e9c9d4938907754eae39b87bea7530eac59a80152282235c45886e10ca62d7c4a08b2f1e063f1485383271ded4e9e1d493a707b6422c4c553a78be60e3c1f1930aa74b23841ec8082a72f4be48da93970f5e4aac96181771dfe457c2348f690b5e1f141dc83b505460c0a97dcb1725f62c428b5d16b14c94e8e9d185b2a35b46b453853a3a58615129d0c615002a00444e3530ba6121ee44a688ed17f24c2a9cdc109087201029cbd2f9236a4e5c1dc939b011218ac3eb894725864aaa9cdc08911c24e6c2d9539f816a043a9cdd2f9010a4b0c2a2939727354e76584873716014e6e3cb87d6a72f1f149cb4d9195622a1c5788aef15a6364451c5399948e0c9c5155397a5f24aac0d492c30b5e12d41ec934508154dfe3c5935584020e1c13f52f9a6aa0e2497c937ea72b080413f53938b6a05449c5c9c713154dfe9c5935518524dfa9c7c01100394dfe9bf83db271d4e464a587b8a71f103434e864ca6ff4e3c1c4838f07c64dfc2d74b6f8f2a2dbc4cf538f87124d4c1f183a9166a42c400a80112282103446b88b10dc2264c4738b5f171e24c43ca8ef50d4a1a7400e8ef722524e361048b4ca7174d541c48c290b6a05449c4c3db01014e1e190937386122a3a9aac38926a64dcc1dc838926a62cd44ac9354a70b06a41dc4959802a00444ac840ea70704bc54b537f8be64c243dc894d12962fe45e8879515962bd45838cd516254dce04283890b6a4dfc2d787c526e611a404492390c5615ac8af81770f5d4dfe1c485b50b5e4dfc9c152c381664b0a9c1c3890b5e1f143ec53818ca62d0c5af9367263501765658b1315b6145402e537f810a4dcc35287c50fad4df64b9879ea6f715ac315537995f22b3c55e8b17135e43b24d2c9a5162d4dde53c9375863a297a9b9c40d082200644ac536f80c2018c1c5523988b20f5c2064c298c82192c6149239236a004c1d592ab06921ebc47085af0be60e941c783e30c8e25fc9b7537186da29ba9b7d2f725d61ee49af894d11da4c328d2d1a521b14db61848a92985348e48da80130c8230a29b2cabb16122c0456e8b0f148636445485363951a0c3451f4d9181da3642614c64b185202149b18469002e4d929b5ca5526d30c9c51c536792823fda9b2c54525864aaa9b1c0850036005c205806102a64aaa9b0c97326c22bda61bc045186d4d6e3cf8a9d06c629ba614c64118513c8e1d583ad002530a6791923900360e3c1f18389081a192c2d781b100260eac1d2864718521a9497c85f326b64d7c3dc894d11da194c4b9936196121b645874c298362004c1d283ab18524be63d783490b6930a61c7864b18524be40f285b506922c6a9afca5515de2bc4543905726bb34d4694535b94c22c5c5818b0b16222a4c4d2820911ce2e3c5a65359958e2a045648ac5149e1c9c47a4f238036005c32f840f0712018479185aea6af1ee43db92e90e5a4bb2969d2d3163244b45524c2998522c5297cc5f325f2195c4738b5f176224c43dc879516294be697c8af8a6ab1f142d95353836206a42d9535187620ebc009534f810e02241dc534da68e4d2e0978aa9153a2a7c0cd8aa2a58705d40a95239810e48e404492c307714d265388a6b14f629d48e09338a68f04bc553533f95be2c0c66b8abca5874b0c91c8087002e186c2d78fcf0912054c0ba933f268b11a42a2534195ee4d0458753438586310a9a0ccaf16114cfe00d8641081532a62808ca8a67b34bc99dc8f119714ce65388a6b14e634bc53352c38c824b0a99bca57266b0c745384c1b98361e52999ce2915954cc6092812702f6038a997ca41265b0c7c53b532b94e64ca618e8a58a64f29d4992c31f147d4c8e564851515b14c86589931f94be0c64548531d959229d45f18a3ea6372a6428a8a96a63311a422c8566a62f1e5458352c3a4720224043801b002e103c1c4806102a64b0c1dc52e78b9a2b0a961c61b0b6548e632092c300360f8c91c86a5081612d459a81dd25cd4c565308a9326270c5c52252e78b5e18542f9864b1f9e0d243d781e125cd4c464a687b8a5cf1a643528089010e0e3c1dd830305ce039c97387b9129a23b4699930f261a2aec56e8b0919ea2c02987caf115a62bbc67a8ab0a61b) (ReplayFast.packedGroup 6 0x273c32954438b5e50ac1c44253843a094c154544194ba50fe18e8a76a87b0e5c54e543b872e2a7aa1ccf69081613042d75437872e2a9aa1ac39715414ade95b87d6a86707c453c54318bba144aa17c01102a550b600b81fea85716bc9ef808711c14ade3e392b7001a187430d941d8c9a078c00981e10eae1e2c15453e58b6a01849f953a195ea2b0c56992e717594ade34d874f1ed2102c20687c900c2018c8e7878b0c3a186c0a98017002249ae1298683055136dea0287a11136320a64dd13d14f11f1e1ed87c698732e443db8d3518712e465c8872d0e4e2bea61cc7b7129e368c3bc8afd156e30bc56c4b9195fa1cdc58247c78cbe36dc3e384c11936509c5c885b9071e3e14207840b0bbe14fc2ee920708d6119434e824724d6192c61c84930b4e16ac7d5835506b2432c9d083a7074a49b48948011256d4e8697b92eb1ac64d5a61cc6d5054e4f942788c39010549ae1d583ad1c2a070c00891551dee424419390a69b6f197c6db509b9f5650742b54db78f8e130464d942721362e442dc83e31f0a103c205853f0bba481c34e9361274249ac1d48db725ee11ec3ce9429927e250447689030ca62bc457989ab15dd4e8661481f70c9949ae9b0838f217e252ca1483a527424d5c9358b16a85349ac97b4db787560af46db864d048a3c8c13f861b069216daa13c69f0d4a102a83dd42520f54f4614f829b04fd4c7698e8ad8a03f0e9480f4c9b87b6326a9c4d38927a22b0c5648caf158d4f469c492c527a22eb45838caf161950961d5861b0029508e2ff8ad6a83b18548aa53e983624fa264dc7c719364ffca0e54078c96501a9d0c3a70ace185495ec0132741326e5c883a90f8e426ca0e83ad2846101402685df038614fc260866d185204a42ee85b9284a29dc5898c9b257950965c883a91631508e3e3941d1722177c1d681c30a7e426c260840b08d6508a70ac61b0eb63852a11c3a9025225eaa10c6170acd507e54586db151950763e3865f0a25506e36d90469723197c5c8541994fa29941868a2ea13714e484d541799ca2a62a0ac2c30689504e5528d7b14ed2f565ea8794a60f006424a9306a8232aac69b8ac8a81f3f8c3dc540b955a2b5c56a90f315b14ebea0593af0f395036566851515b9502e6bd940194ea1fc453953e1830606141765339a67229d29eecb0915762b745808d2f161d4d4e54b931b1b39459e1648ffea0f71f0c2794b91a7c21f1c5c885a727ae4f725c8c7c720f64d4c2ee8b910fb2177435287d697231f1c9f0907b26a60fe429f846508d611a45c884c11f0a0f8c8b385dd2802177c325940b035a06a4a034f8b86c635ec7c5833ca817070c1d9812927ae020408885ab016d50262ee87dca80f02dc03f54018b720ec41d794070eb64d44a0054079c2a192ca00d1410022007403c88b0a2cf1f1c9f0907b08ca11ac23484c11f0a1d241ed840f0a7e17749038e150f9e5004a0383b322ce068c090897aa80f0a7c325808112ae4dfaa02cbe1153950061d883af27cf004477a83291ded41ee26084111ed2102c2ef85b7003241ea5c8d3e10f8e13047c293e70362169c30a93d7002a45542078b9108154f9e3e384c11f0a4f9c2348566a7cf130420885390acd4f863e393e727c217743ec87c709825004a01c6a521cd50069f387c727c24ffe2ee87d6a7fb021c1dc53fb8d4a1f629f3c7c527cd4fe6548831114bd4fde543831114a94fd68a0893b27e30054009801111ae2dbc45853ef98da194a9f3c7c727ce00641ec9306a7cf4f849f487c7240e177429c853f0bbe13041f1840b08d611642b393e727de1a749f853f39a4a054a9f8c3b3038604a43268d2503c2043c18150bfa6c242fa9f7c5b9038604a43ee869b0c9a078c0ee878b04fe0d649f68af5154a2c1c58986e126ce2d7c4cf53ed8f2a24ac5e887a127d70cac52153e9810e06a447085b6a7cf1f1c9f085dd0bbe022404288e10b6e054c692869d0d361f729f0c7c727b7130487c53d195862eb457a538991de2d7c5df89310f2a2b2c3fa8adaa6a70e242898019260f422c2db52f9959a2b745d68b12a4d71e7449f893911da2ec44d28653260d42fe5ff8bd10f3a4d02845c17920f706a40a947c78cbe1f1a7a6c3151de930a686582ec8f8f4f6c3e387af06fa0dfc1a48f4d00c91f1e9a987c7236a4f6c83d90bf279e4be4614838f21160fe4458808311c6245c93586a50d3a00740cd9128a4d7238c04185f327c1422e8da93cf0be60e3c7b493e30e4613c4935801511a24f4432191290f7e25346998c2f2116497a9a9c7c520f542fe83d85f30f8e4f6c97c8c29071e0a9c1d5829f074a4e249f18151091e3da41aa8469241a0d64865854501a601941be93530d4a4bdc97587b912962f443cf93d30dd642fc1848a6ea7a72a341848a74a6a7274c8d2d37314ed41ee3e391b527b64be461489f316c248d42d885af010222c4041824706923da43d7914120f6238c3219129033600743528ef5114e48dc10091a5065a232a83dcc2925f24f6c5b089f3236a010401e84690ada48d402f80290752229c0e190dd20f51f1e9ed92f918520e3c1c4935321ee16bc9c493e30f8e13c400a85f3081a020c9e993e58d4a1a743b553e38daa0d342da53db8cbe4f6a9e8c01127a14f760d887c507714f6e9ee91b527b60ee29f0d0851de94f6e97c93db236a))) (q (q (ReplayFast.packedGroup 6 0x4bee34c87d8a5e3528c08752e38d4e549c32f95250d4a509c7b4947a805b02240165187a8ce15127c0d2fb25c6461c9788f80aa630204041807f20b554be5808b0f14be2a44a96c72d11e954ae0cd8a9caa53085c17f55278d4e197c20686a52a4b11643ec5523a5ae2b629dcd3b9159d548663787f0aa3f519c95588e12a3b021c961551b951654661888a58aa0b2984a73c3111525116635394e708b21a5434e8f69081651ec20654e78f961a9a22cc6a729ce197c22c9504aa2745b453255059ed2102ca3dc4c128ce1e5c2a244598cbe1f1c35394e70f9e11649bb86a70f8e539c32f87cf08b20f8ca3d85b9240e544ca6a893f11da4cdca7b95052a324d849868af114aa411c5375519a902192ca8bc21b05fd544e2d387c90d9a51d2a3dc4690f9e11641f1942b0a8a53eca7b95131efa4fdc375947aaa2b2c8c32955138c9654464ac90ce88b31164355550f86222a4222cc4590a7e5402a86ca572a170c44544550994b6541e1888a8caa0b01e49fb550386222a1aa80c2eb03ba252222cc46508b211a4a1585451c2a192c06a8959114e020403f830129ff0c448585363a6c629d2a7ed38d149953ee52594f9863a2992a7bca5b29eb0c7453a54f1a2d23df2a75ca5106222a0aa73c6a707c6197c289840f081a0e2491c84690d4a5084a7594e729e22b0c5668079159153c6a788af714be2b7453c81f129e714542b254f1a9aa24fc68b87f515a601e456c54eba9ce53aca77ca4f29db0c7453454eb8b9a4ddaa74c31d14f1539e9b7806328ce0bb40ee9078a9cb24443bb54e3a9ba2b12a70d44315b9537e2e68b0ea9bb173458054db949e0c4454054d9a8421a146e75183a3062f82a6bc32914bd46368c68be0a6a70fec9a954d58f420d846428a64a9a750846e784ef088153465808add161e368455d54cf86c20db453254cda9924f72a65d1a117c153263d0879d19061b6c5f08aa2a98f1a4c3ed5449863e28ba9e5d3cb1a6a5122a62caa5160e297457f8a8f0e6e34a469a8b32a9835304a61ca890632295aa60d4bd297f1cdc40054bd94b20c6454554bb94b20c9c51e54b9872e2a52a5bc7b9296e50d2182cea122aa0c12a5bc737287552d62768440a9672a846668a9ea9632a8c4b38a74a95f2a844b38a72a95b02d401e51b7a36e29d2a55cba112313afe75f8aa8a9532a9c2e68a96a94706bca5154a7a5962c52a52c1a70add528e0d385b29d833b04567526da4da1ed2a0bcd95282d52862ff8a988d4f197c353549f8b6216d430d88e0a93b0d0c19e81950279526e56a8d1914753ffe7ff8a2886770cec4398896a9331de41318774a92f28cc1938a4e9af72a64a218d7aa8cb1874a32549594fe2a345448a8b0e3e2a0a7adca7f150614047ad54939632521aa48c41f199d523e53f8c8915113d6e53f8f5b15114b3677a801322824b3448f548d958a2afc6448aaaa9172c0456e8dbf1575522600687dca90f2974a42c311151d510e2e68abe9087210c0fa416d983605b46ce53e5856a29529bdc2c9151d4a5616488748d4f4deca1886a71e1e021c47092950c861aa2935c64b12b11a9e94a86a70d512566058803c8d4f190c9bd943128864a544ac86a708d25154207838927c925664ac92950fb525669bd943128864a543e3861b11c216d4a3389591dfe11a43584959881e25640318761038a191c9355483953a2ccc543526da4da1cb4546898f154549b654f898f1511416e00891412252004c82d926c9b171b54044824e98db24ec6368d8aa9031d747114d8b8022450400988b11b1600725f1cadd159a29e45f18a42a8c351842a2476b810a1daaa3fcaa31af629d2a3ec14d00fd51ee3298b23220d4d6e9b0879512562ffc5e893410ca64d6aa3cc7c928ea16baa3bd36107c601749c4879512562ffc9a0865325cd50aea1592ab28a61512a3ac4eb11c109c613882eca6f74a543ee52b7872e26cc74a8340a52b4adca2f869b08b211a43e3929528621f343d7877f26f6100477f800b28ce5184249864b28de18ac04281af25a7086c18392d2a8e70e6453e537ba862103c1c4806100c616bc2da8f0f2482269c05a808926f551c61b18342a8df15ac05889c6a8db05349bf546b91ea42c294ad2950fad51a62b581090c9600f2a33c5af28a616d294ad2b7252a13047c2840b08ca38543a48513240e14fca32861d0b4e1b54711826f04e20bb4a3154658f8e0032a31c011220b3bdc8828ef4a8c316c49ef80b326ff192c03f52958f8e003430e9461252a11a422c942108d64dfc7e690dd12f54f6696182eca6ff0184207854501b225ea94ac7c7256e003430e874928c211a422c9421166e192ca3193d90802151403292c30b6a4a54369937ea52b436406a898725294f661c493d90daa16d414e915f060d518e030840f0a8a034ca2d5461a56e517e32186aca2f32b745808c891575287e50f9178a8bb2b5ca1a8c14a8b70c0417f803d04264552a28c39f15014ade95b9431288651442349455081e0e242da8061134e1a6c6925459962a515e5308319152551569558eff28a706ac9615451a56e50c4a218f69081610342da80610f5e269c4ab8d20a89f1ab43418306a89b085c183544b8c2a18642b5895f22aa3c344e350198252255c80c8124934b2be45858b17134a2c8c44d5449954e2c045848a91288f1cdc5995445950e) (ReplayFast.packedGroup 6 0x4f34a19847b096a191c1be94270cbe4d840f082ff28524bda071d1531dde54e435384690f8e17cc74c90f70b6a3c3c0a4834b1d120df43e587970fa2197c7e6938b0c8e07842f682ff01c6185400981c50551038e1be806507c6044c3f9840d01c611ac09292e525d62e445b79359230214543da894d11da345c6278d331076194c98e8ea50cee0be436c8a8a8fe70f8c77f8401213e437402192130fe64bc2987cad315e62be48e0930ea5e32bf45818ab31b2214045f7889708a51fce9788abd15be2be4588841f0fe54bc65c887b5129a23b4699930f19e6194c36c9522a4272bec5858ab515ae2c145c89047a38230ba744c6a722a63bbc74c85b50696052478783592a7211a43e38e890c8e411c30d80130cbe07843e792131c36103a909d36106b20f8c909840100ca09dc17f82a925ee1c8c9be893f11da34cc3299293a92a511469c8a54a427386c20550478d4e54e48a98eef08d20d6474486470be60f8c823865f29462e443da894d129623b45e8937d2681411e77786a708d254e48a98e990b6a052470d94269d133a6487b83e311ae233448b8e890f9e0074823937d0db62c8c4c94e89a5e23a228a9ceef2a721a9c23487c70f5e454c9e692132865454e1f18e9921ee3c3c9af861b2526454c009529391ae233448b87cf003a1b6c823899316be4a4a823c8d7003a1b6c34a88c7208e229a9afd39326be3a2674c90f707c6235c48b801d11c61b6c32f953113261a745ff88d112223a229c9d2f126bf078c1a752f18d321a7c3264eefaa721a9c3e38eef16c216bc9af92f10d9a1f22978c64b096a509c32f95409ddf4bc4a9c86a70c963bbc1bf837d00ca1f2c3cb84b527253bbe353864b2a7a4bc41ac83e32a7e54ec00e89170cbe22c43758eef0ca554fe353864b0cbe550c3e388e90d4d54f697895390d4e1a7c3528f692a794bc635387c70f5e4bc47069234a5e31f1c3538dd508d24bc4a9d88cd007e00f4183891d0616229a978d2f10f8e1a9c6ea865f2a7e550e87b95418c8654c2a9fc5ad06a14bc63e386a71baa54e434f86a70d4a3da487b84690106020401e803f1e1e1f1c18392f0aa7b16d41a5877f0da923a62d688e8aa7718740a89021279d54e623495379c525102a72ca570e6e2962a51caf9161654d458b549596024c3457754778a2a3952a2fcb910f69513e5838b132a6a2bd2a14d42926f950ce2d785b1096a052403253f187322a2a9dac69b28bd4d7e353923525ff0df43d752f19e060c2485852cd960e29cc1878a8a9bcf322c3938de69b272ad46c98b049ad31b6c6b48e00a4732b14a518afca3f350cc52f4f31803a229c46b8723253137768fc8a8c9b230e645444a17a9be2b224efc36d1c011f4e3e9801c8ec709341ab44698d4e1f1c3b18469098214fc90389d7a1963774614446988d21e5c353876308d2197c87d83e30a8a436406a89d70d3a1a64323801d114e2344458891711961bac2808c371325275e3b1854501aa4364353865f0f8e277c7b4840b2872473c4eb8d91142e262a6c8c615088252547d3856a942f0f8c353876321f6197c86c87c70a8a277ca1c85f31ed2275c32580d525e20c0498a81e3069e0d645b79181142e54d452f8b0125fe2a4250bca1513aa2ad457d898d147a296450b93b496df2a1c1cc935e93af17cc787854501aa4364a69861b292a2dbc46888c711962484326891d083e275c4628b6b199e3cc25b7d0fb0c96078ca0e834f26ca4d841ac8b6f1f362d7c4a0937c96df364457949df81ba197c20090cb00ca0d3c12282470c9911a635387630f8e2dbc234853d24723da487b86ad0c8e00f4a2789dea47319b45b9c40718512dbe35390fb0ec61f1c1f1854501ba03545b7865f24723da4787945f0c8e480c0408b72a4730f8c20090cb00ca0d3c1a88245048e09040a7890916e7245c04193f096df1d8c2a280d501ba1a9c87d87c707c62dcc5b784010d592dbe8658065069e0914123890916de22c25b9c66d080e43323b1c6a70ec6130428990cb0cda0b9a3b1c76308d2197c20647d38e3e235a3b1c6a70f8e1d8c87b90fb07c6197c20692390fa61a9434e92cd2a6250845b952cd8c9651dc1ac9361259a194c5af8bff128224449be8a5f16022c3c58494d98e4a3412a3bc34f03b60b9a97ec5cd158d4b369b08aef15ee2bcc52a8af125ce1c9415a90bf29c92dce48f88b1003a245c49086eb16e606423e9c65f081a1a9c87d92cd0d361f4c32f840d259a1a6c35390fb0f8e53643219476a59b1a9c96692fcaa6b267c5918cd0aa670ca452c546586522952966c65f0f8e1a9c3b183e321f643dc207849d2a664b343258b3528ca50729d0d3a115ed4b36484891f114e020445880310076245c041807f0f2a1734966892b0eda146428d8bb717a241b429b816b0f4154ce35390fb0fb92dbe46b8b6f122d460656a8a5115ae46045415527958a293c5639181150154961cc8a8ea947537402d54958602528ca2d546198de3802a25c72524c54b8ea4a8a8e8ec712d41c490cb0cda0d3c1a88c2902a21d8c123824527491a9e3e386a708b2197c97194310f5e1e5ca928d211f0a103c2058eff28561a74a33946109d2512c8b6cf7d025e45b2a25d44b0c56192c0d790ceaa4b4b8c32f94310f5e002c25a94672a0152be7638ad4a8f704bca5794b1153a292c53287272531)) (q (ReplayFast.packedGroup 6 0x531419687948633292c18c8a7c865b24ac498892917f22f445b58bb121a2511c1968afb15120b241cf83611f261e7a196d4bd1a521cdc6798ccd20ae25b44fa8a7f185e107420c83a3150639f416888750a3642fc19692a3145919a63348458a88f295c52c944714914efe3ea93a7277e55ec53291ad17661e52abdc12f064a292aabbcd29148d37763dc87b51bba1cb46c8552597221edaa45cb6b16991f563ea87832761473ea928b149bd3481c2d84bcd801a1a8430b861d0c3617ccabf86610c8218fc5e691cf2aaa55ec6f483592b060d5c128829d060e039ca458b1315962b6c2e69576a9171e54494855129165384ac395899b7e3a94562558382a2516a6f4c6411bd24ed2abdc37705cd473e00686170be616e4aba85a90b4e0d64865837706ae473c128829d060e039ca458b1315962b6cabbc7a11bf63a92a45c79512562f443d0948a979b185c2f9958302a20d441ac957b2aaa55dc57f8b1314ba2ae45478acb15b6107c66785cd179a23caabbc7952aee24c449494e116d61544ac3958529c5561eabe8abaab0b107c64486790a2a42faabdc5b92aee2bfc5898a5d15722a3c56d87a1083e24fc6998cceaaef1e54495957717a21e84abd55838c3a186c0408f4caaff55fc1d49492a20b0eb41d58011220955fe006861b0c3a18fcabf81511f6a0d441c68061030a560624c90f6aaff190431f808122663d32abec5cd15554f3e9e78b609e9b3d34858510587560eb488254cba9962cd2abad57506a155ee58095799576107c56e557792622dac4958bd10f422c0452f8ccf152155d62d4800ca76318f49d85573874e0e9400953b1a7621f6aab8cb152adf0ca453053b18cc2190431f87d70d4255bc9008151288243ec81d8beb0bba2564066838f0b1a4ac49d8556f8cc21f5c714942386f60b9a5f7cbb117de4bb482b9422aadb0d5c154814f002555ae87d81fb16a521be43787b6aad3481c2a4548982a252245b0556792b2151aab2c5b10b5e05242468064aac7104c6a955618b7211ec2d7555f82a22d847da83510b6e481c0c2955d896e17c2aadd2072127152484985409deb004477a5559991e15ba82fc01522aa417a61fcc3f185d555e1d28010aaab15042a480db0b15554e3a1880caa8b005c0a88b6101aa52242ed81fb1851548e93494aaa997124404154c7892200526f4c1511bd1458e03191629bd318fc32080811bd152ae353856ea91316dc25b90cb276b0d441aa829f04a14c666359056a26718fc3209132a6132c4c841c32114f11f1e13c838c8d4f18fc34bc6410079104657f8cf3160d038e07184c108b2104434a95448cdb52ac74f441188b2548c07184c10b721f1c1f186a70eb2003498485dd0cda104498c93888cdb1a9ca9187c708b24c2407187ad0bba2d4c3ac87c928ea1d7c00690b50cda1a5c01782bd00364b2c84153098f8e548ca4486a6a59700540a785b68d4f116407186a70bba130496584110d361f6a965d4c708b13e1655e902f16211a9e22c952301c6197ca6586a71f0a4ed43ea4f8589823e141ec85b702f2457c00c815317860f8c9659308a997038c3e394cb240e554c2d58fb4aaa7532c22c952301c613043e392070a7e275c2db815107b6191c84653db861229da22cc4590cbe4f6c07154cb8cbe548c8a5540386da29da9ffc5ff157d3bbe777821aa73f0e5c75f4ca395422aa454f8ca314f94d4e026811ea61b4d4c979cacb154a532c56d529394a22b5469c8a82a18f1404555446588ca2b5a85fca4f04122a027c0cc8514e511965838bad158d1166a9187c71f02003432f846508b20fe43554465a7fe548c07184c10cbe3e147d58f810f8e1f24391800d0bba481c29f85df0a7216e41f189d721ce11ac23283f91f6a053c0e18129217e4e7c9b0864d048a0d3c1ac830125ee1e9c49f88ed1a664c3494950bf829e05448638e150c960c1477b8f03061624727c0cf8107b61a9a7c0d3ff2a46038c260865f1f0a3eaca0185dd240e14fc2dc87c707c6275caa985ed1f023ed44d290bf08ca0fe40a885ab029e252ca9884f328be091482d92f3069e084c13b82a8aaa71924aa95403a8064ffe07194090f8e4ffca91800caaa71774903864b1f6a0544a985551808200f42b6554f94b62bf4546820925b155362808abaa6074c0c578554b949e2b1c561929914d1552661a87f4aa8f2a5454b8d9b153d551634e90e6aa87297caa0c327148525de4bb8a54a8f751ec9d35303a6061592a01c0e309821a7ca01553f949a0c4453f4eef853a3bba5b8c37d16e154f668194d4aa731e544958bd11b6e4faa9ffd3ff01c5548e1ed80e30f8e1a9c26095150cbe103aa8ac5a91f6a481aa5bc24506ad038e1ed80e2a9472a9c55d8b0115ba2a44566841f0bfe0b24921530ba6c24c2c58754958c2a186400a509b8ae6426aa13c4f10ed14c762e68a80a6172c2455d8acd263a2bda965d30b154a2c4c5838af525961b848c2530b8f2a535c495892917fe2ec4a2e94272616267c9775429aa2a3342a13d43d133e50da9c9cbb10aa24df455e8adf16063b04644537da96e1ed29afc6d9263b1c9c877446988d22ad2978ca73063e28f28a9cc1f03213bbe14c827e9d131ee417c8c8b1bb91fce62b8a8688d32b1c57d8ad7081b145464442f998ae2a2a071d5390d4e11a43e383e31dde454c1ac80e30b5e) (ReplayFast.packedGroup 6 0x12242468444801f003c3ed55ef857e11c2af6ce81221e39cc30a861918190b665e882d90f3d47c68f89206abd734645494459abc2036c5d98459240d40fe81f8b2aabd305ec0be82e8abcf28bc5f08a42abcb2b640cd8adcabc71ce45b655e18afe436222cd1f108b1577e64f92a79d224a9c5a555ad83ba07faab8cc9f1006203445681bb2b59003e0079570abbb09140fb9236a93b000c16781cd29391ece3d98656abb70a7c1a855d985862192aa9c241069d3af628a8a809997383c3a68e228f670b0c0f69553199621d2170c37d048e0d52053c7b7129a252c4768d171a66219c32b85370a5e19dc053878f0a321ecc0e587e905c203144188ebcabaf0d6c69383c9037e04f2aeac5ff155956ee04a80910c7156ae0958d26a55b02540478a05083e114291acc6b13650dd63b28b23050d0a3e1f886030c0a48d42e690ed051e1bdc49f88ed1a2e4ab2147c28706ea327c40687432aa623cc4a5828eaaa70fc45ff8bb725590e8630186051b4e0e8464f95530f6d4b4e96985b69dbf020c24c47b38f1e146c41f81cb039a19dc3d98743068a0cf440381611dbd50fe2dc94d4a3632f8454f519f97c22a52685cbe11145108e2e6891e8823557c8cf8010865b46c4032400f8f06003c52e832d0d5a038c3eb95ab287e56ec20885dd0a8215fca594411960e2bfc39b87b5129a34cc20888ed14ba48b41028207154a2bd42238acb198a2b2c39b87b512a22cc44a68d17129e28744ee89950ede0c7413590a3193e1fb44028e91103e395416887e707d6108c2998d0b018d56ee5528a5d15fe2c1c39b88f51b2a2a3c4a68d33199a080ca53910f296550fe00787d714ba56ec2ee90fb287d56ee0078aff2b562c1c39b87d714ba0cb435695bb245a1ed4103894d12a223b46998b3108222b2c57a8cc514ba111c3b7943f159628744ee899521f616e45a982572ba7428cae7c63110061334adfc8ad2b7d56ee196800f15fe56ac58387370fae297435688f5151e50fc2f9832d06f643eca5385e3298a349408195af81c20ba2ad5c00f065a1ab43eb95ab01c656ec52e95af154a0c744d98a7712a2002cada8b310b72192cae795d19a762902ae7c2e9019a511aad7c00f0fae0cb435680e32b76510400595b516a6091c32586492b5d56ae2f994a70c922974325890906222a3cad5810908be15baae6c14f1f6a37a2ae5c64b288d57260a8955f17be0d5cae3c61904960042827c39b209d342e02b88031166342aae2c741084e19d2685cb270a06342aae1c5030c6157061d383a51de956fe5938503037618d2ad7c3c712114b4e3258151121148d637a959919a72c8c6694801a40e48d2007c32d0d5a20040078f710fae177437f80e30f5e56d42a08f4b0a9215fc7238181213e16c47e78065002e02c4315802d06fa46d49695345a40e516406e9344ab3f432cad74f718e02123c28584010bb6131a77bc2d11f75003eacb8f71065a200435687d70dfe038cadd800f0f2a24a45d887b9071e4aeca1e400f8dfe038cadd84470ede0ca45278795125624a44998bff17622cc40074c3180223bda007c9ed135a25943da8c310e86003c2dc85cb0b9e56d4acf812f04ae292c032837f0f5d56f62668674811b16e45a985310c6618c412b808cab771bfc247850b0bc2131a007c6330c62003c40688ab0a060fcc2558652ab73123cadbc50b098d4aeead79233257556d600587aeab6722ac28155b1852e1b52ad7c351069e0524ad24f71865a1ab42f983290bfe294418a832b14923dc451455ad8a0618e2ad5c5670ad210c4084864b2aa156a610387430ced4be656683f325f2569e2588652ab4b091c03255a3807200dc33c55a196a648d22ebc48f098d0dd61ba85d6813b174404e559f80ae200c4598b270a06003c31b4d4787c6351c22c559da1aa566e17390fd84de43f2827cb7b209d20064009532ab330fcc37a865290032004acbc32914ad27be3da89ef0f7156560df8638ab2709bc173559189aa4012400c7370652200418a832b149228a43ca893116d63334101910f0bfe2942ac7cbff17a2330aac6ca73064a2962ac5ca57064a29c21e8c5410a9215fc72342d985b20f42ac1c1f102d1558647f8bd1113655845bf557b821210c4020556995fa333458253b186520cac51453ad81aa1522196c32d2ae14c661f29150a1a32c1473687749947365453247d595462ccc546432d865a1f6a26cc903129d0cb631e832d09b229741888d29151d0cb6196870b2762136469487d529860e5c98c94bc8fab434469a8ca289b30cb438593b1025e38a4552432d89b21f54196863d14c22c5c5548b1116062c2c9d695118e4a498a26cc63d09b152ce1938a4089b30cb426c8b130faa2a9452e8b0d160e1b6c57f872d24c70d849314bb38afe2c7a26cc4d9065a2ecc3ca4fa381f600f25d9c63d176513663ea8aa7065a292c3ca8a9f15461cb42c7892b126224a45e888ff16d62ec43db87b50c7a2a7c39689f929662a8410386db19e61fc435d8fa3099e0f4c25188790909133e26784d9122634cc67954c58ade117c2b44bb397222eca7b2cde9240e3d92196c63d0659516606e9568a88f192448453bf86c60b0c19e4f93825e2a7a196d3bf065a34a4a2c432da77e1f541968d2927950cb69df87d50d4219a41968d298c7e1904330951105d50e8e08490ce865b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47be2dc920729aa1e840fd835923dd4d16adc85b0a3df48dc127c64104a9089600787cd049e003c11291ef12764c5c58383ab0502185c2f98b1315fe2bd450e858f28820994a0e88db11821b8456d8a1d132a2b2c28a85cd19aa3a942a9863322de24fc055818d11da3eec0b481e914b94c5e3c1824b0eae0eac9a286d4a5a724ec1d595cb2a2a54ea132cbff17a223fc13251ef801e093c112826b290d35f624485ae915b0ddcaee445f892619249694225801e1f341278aff15ea003c22f8b1315962a941b085cd0f4224fc476959912862cc46998c4f1a2e24e44ee89950ede1dfc1128dcf15b6064428a8ce707e20fac4328b9f014a0b3c3f188ad0a0600342f98630844b1dfc3c18b1315962a941b085cd0f4224fc4769599128a1fe44a18b3117f234cc50e89dd132a1dbc1c787c516ae29741888f07151e0ec41d78ef5099235f498b92af02d255c40df82249afb124c8e391630b5d2d5e2e687a1127e23b4acc893910e6345c1f88b8d21da14bc29b86f70f1e146419f833d02be0734aef454396da2d5a22fc45f049e2c4c57a8aa506c254d41f186ad14ba0c7453b8bb32965117e007824f160e1e0c071845f1276192c3568f710a8647bc32494810102169c9d645438f06187432580e3070e0804a3186490a85117e007824f160e35f41278b070f06003c07187892c0e4c1c32589090d5a297422f8311151e0ec41d78ef4ac5b162c2a356078c92581ab10ca11255a27f29d0cabf19aa2b72803c013002a22c2135c3a90019093e135824f0ede003c2c787cd2c4217cc30b87c51c5250743ca892b126224a44998bff17a223fc5b585511662391435684472a66535c1328985139a2bbc52a8ac327422b4c97392af0a2a2dec31887a10f3a2e7c25382692ae1099644d899f19a21b840b48027095a0d640b78265069e327c11588a10d7a401c3615619ac322ac2a0ec00f0f8a185c30e861b0f06038c3c4941d07c20054a8a9555098e47bc865955296572cac33c562980321262b10c00f0efe09ac12792470d5a38a4b108795297a5194007892b0efe491c3e69629263d58ae30090a2ac532f44007877f248e226cb13c315263958965b09623a2c65222b10c77f248e1e0c0718bb313a5587e2a4894905d607dc903561d8866586e69291e6a5fb4bf4584561995de2b0c2068ad2aa732a7c54c8a952636322297cc7230eae44a40098011002a497c61788d0a4632b1455f8c2f15553f9ea17801519f9266e30b81ad0352583c2db426b849e003c3e68fe70be6185c4cd8795125624c4494893317fe2f442a88b312c220cb4722899913c22c0457b8aa716122b3428a92f9214621942a982cf05a2109452f87e704d620124cdc00f1fce1f1430e861b049e1f343c180e30f2a24ac5e8899b26ee1ab45d995390b721524a0e83e128cd266e0078fe70c2e093c3c180e31b6e16e4b0a95551766266c1958a389337585c4cd9230ac2f0cac51756158f2a5824b0a832114dd5856370958c9fcf093c00787cd1fce1e544958bd129ae58466db94a925ce266c97e4fe7ac2a3f9c007878301c642242d893ad2c22054ab0ac24f001e1f342dc96138f2a24ac5e88db729ad5836058810e9fcf003c3e6878301c6093c3ca892b17a25834b0993771b6e52a49738ff70dc229cc7f38ac6ac2716c42a492c32c2306a4006560fa98a5562b06cbd10b7236dc9bb560b8c960202b04c92b17a23fdc4958bd1165e29929f1c011002a4f8a2a1cf7101025824032814701a6150c0c3857f013158261219236a8c7187430d92070b4e5204a3156078b6251b4adcd2c30a91117e0718e150926117c2db80b30a8d55d657b8b8d159936e60a88db9078d093e1278e28a8b3186c30e9462a68b23a4006424f8f06093a844c05f28b1093e12786ad1ee242248f7d34500c94226007824f0d5a038c3ca892b17a23dc432591ef2aea2ecc2a493ad28ce125484455758b72003c32587cd2aea00ac006861d0b4e1924a40801127c555d62dc800f0f8a4c1c4ab93e39a16245a8f7cbb32b3e0ea44e9424f8f06093a1fdcabb2b0e467a196cadd29c22f8454c424f87f61ab4024800f0e92192c3e6879512560cb412780e30c922cdc9f191ef17a2276c00883af13a54f8e007800d1b9e26ec3c49574a3df18748d943fb8c960cb41fd49db922e108c68543fb801e1f3432483fb019a2522451ce4523dd0fee48b88a308460fea196c24f001e1d24adc806100be0de40a4959f065a408460b83ad27c609349e7849513b556e612780e30d5a56e4032864b06ee57f43248329114d093e00787cd049d58161d68f23002a004448f424f849e1ab2ad6d19f1575471607e803c849f458c12795ad0f1201248b180e3001e1d242f8864b0c92123c36a91c5001a373c4dd95758b1211c2127c00f2aea093c0c19603830a0ba2ad6c64b03fe4f82127d1630c921d242f8838b0c96123c0ff86d505da093c0668080aaeb1e544958bd122c656b42dc800f0e924f842f8864b091e1b5412591c500560034aba861d06b21e848a051c58f8a47142db560181b243d2142cb6b1b461cc433b82850eed3d5e39887711eae2c9a27ec65509fa194a729c5151ca557fe2a285411c8e4aaaafec247078d394e7208e52abf7054404155f9a14613f2afbc48f244157d66ca8bd914f957ce59c87ae8d970524365832cabe3) (ReplayFast.packedGroup 6 0x2f366998c2f2a7d19861888a4e849f093c5e6446d8b5e477c2db424f88da58cc11295a7049e557452e94850cc2450c89c920129020c1a330c4eb0b5e16dc2f1915f2212054a127c46d14ba0894b19800f290a577c12785b12586198418e82eb14ed51f64f9947d0b61583e4548847908e07d2947c77711fa243a8b8c5cd22e144ae16483611fee0e449474ea39d462b6a335c2ad0e6244aa236cbcd001e0894ad3963308da5574b0785b10b5e1f0c27591391c5219ac961817722be19841839210ac772a8cb1ccd051495583e1128bcd2b4e58cc236955d16a6178471481fb070218fc176865d258616da634d44914c91976275849888db003cb19846d0cba583a335c7af17b619ac634560f8b621f248da92c32c1d58de1888a5aac1f198490842538036094ca63465d979a11b42d8800f2c66577c320865d0f5e421ca9dc0b5219d50be0308498a1170ca45254c6982ea0bb243bc1c114791abe54f8aa3152a2a846978a988d2f1e5463489312a7621dc5b58d27267111b65e6963316a611b41c093d888db003c1128bcd2b4e58cc34b824f0bba178c2f086af0cd2003c3e48cd7057e11b484585b718bf18fc24c446d801e1f2400c9481093211142db942f1bda06a492481c308da048a127cb530e2e581c15e87ad0cc2093a34bc6970b6216bcb07899b816a1a9a34bc00f1336373c2f085e30d5e53148af85b70d2e335c62f4697ac0e0424a638696ac6b17749a25633844a1aa2b18ca9d13d62a8ab17cad315b2434cb13cad50e4a2b62ae5cac32b962b129cbcdc10f5d335e043939698bf531466b857918be0432b03c3af0f91266e4cd8dceabbf0ec43e455dd810e006424881530b6d3ba6537909d1dd229d2ae5c72521a556e613c817700c9569e112863d0d51561624785ae820f5314ac2810722a9562633b8aeeab0b192401e94c4aaff12b4ad35571a6de1262aaec087010a1d9aa9dca9f15462a5454c871f15415336a3685b6a93b23fc5e893e1275d478e27791e2a7c316e450b94e325fa16bc36d93e0a90302d462f85b7096e16c2a31c92b12622f445b594cca85f162491553e188f626aa9efc43328414f6633082e6a777285cac394e129c634bc97e424f8c7a093c13f5317884e4bce2128b6ca3df0c545435151834606b40934f4d8f3a1e841b0916099fb4c8c94a8a8c99af5314a10915f086233f265bd3df26892f3611287dc91f72a9c5668add15221454164886484d713142d74225801e08943348cb711f61f34135893b07564c5c5e6426b844a23ec65b800f0f9a335c31e826a99af003c3e6845f19ad23ee00787cd044a32dc57f800f1e9a2c4c3e286a11572185c56d841f0be62a9452e858f0c7a2c1c1888a8f05fe080c33c88f311f223ec5b58d3310ce20f45988c891ea239d43c7852106c228744ee899526ce359c3748c9f10562d2c11d949d03ad3d3600787cd196e29740079485277632dc57f8225099202247a6800f16262a9456585cd17c224fc6998c4f0d422ae452e8a1d132a003418e8a7723de480456d92f3013e107c20683e522a219e27a6c00f0f9a32dc0078f4d290e4eee986800d07623bd2986c3af00193d360078cb7044a19a4044863d001a507490385db0f161e0c32086612402095491b93bb05d60e1a65bc225001e32dc3e68f4d0c7a003c3e686690f8a2f327a6c225196e18f4986826b801e09ac334863f0c822f348d983ab00223d32986c225196e18f466bccd7001e18fc320957f2c4a020a8d9c3ad2abe01fa66bc00f0f9a003c31e826b0cd255fc5e68cd72a8a0eac1d68f4c99f31c3c38d81491bd1335e007863d0c7e1904abf9545010532de00787cd001e33e411286a10c2e17cc3e294d7196e1e544958931125224cc5e88b6b0aa22cc41fd832d2b12039c66b95851ff72b14a6e91b099af0cb41fd830704063fec66b94e29ff74c348d88e850cf132de112800f0cd21a8467c86170f2a24ac5e88e292aaa3fec2dc8cb70f4133e600787cd19f1067e0cf8173285d33e60078cf900193fee0fd92072aa93ac60bb838a9b6312dc2db4cf9a9ae003c1128db10d4218f41c78eb11ff6022414083af2c4e1e544958bd107f624a42a8893116d622745db91b10f421e741348c830dce568c67c4ffb9ff60e3c6d8800f044a1a8431e8eb10f2a24ac5e883fb12622dac44e886723de0cb4b1093e125fa4f648d983b2a7b352a419683fb071e4f641ac879f0b6204ac1a086b7185e173456253e18f2a24c45b5889d12562f445db91b10f421e7420f8b9906b209a464186e7185e568c33c873b0e72518c9ecc3b10cc24f642d84ffb871e36c400782250d4218f4758879512562f441fd89290aa224c45b5889d176e16e48d887a10f3a09a464186e72b464f840448281075e33e667c832d2c42107c6178b992b0a19e439c86011ff642fa67cc3590f2a24ac5e8863f0c82198447589db19f20bb29f0c2250d42003c6d8879512622dacad1892b17a20fec44e8bb70efe1e248f7832d2c42107c6178b990cf21cec39c93e128c70ecc85f81891ff73fec5a053e1876216e431f86410cc2110c9f193e12aba13ca8f7c00f133634a41d94eb18f2a24aca9e85b929523ac42e68a689d63219c75893429b63535c1128669283a481c2dc878323de54f40fd8db127a147be1128669283a18f468191eea83b16c42a481a92585)) (q (ReplayFast.packedGroup 6 0x2c423b5c0870ed55a0e18f8a789b17192c236856f11d613bc6c55157a2ae29bab3dc4c50e41320e48e8c49269924761278c83123a19a4b3d8c83240e2474334863d0bb61904844967901aa18fc5c24bcd9a662f34949567983f60baa5c2c07f010602047f3491dacf2320c293824f1892163c35584470afa55c448e871901c642245d985410a8e01242dc85db01aa2e141ac968312fe57bab41d5dd057e21fc2384b85a6c24fe43d1893f128234cc6d189032a3654249fb80791aa626ac3928e9d079e134c6d78b8509092476325968301c610041fc846b0e4209f413d90191a82229c465831712395a0e325857d176615042a380490bb6035432495eead03297c5218317152157be02080832bdd520ea418af8acff2e443928b0aacfb31243ec56799a5259e2b3dc7970a8159e66418c490fb255c4b2387191a4a038c8448f770c9a07840ee830305fe0bac1d880db021d3ddeaee83e1250611b41804c83849e31247bb86a319062b3455d863d2cee2b749ee8515083e23e441e855901ce4fe498cc641219d320e1278f770d464c646419677ace2093a641c24f0d463124641535d958e4d7455553198c7a3dda641c04d2632320c39286db2cee2a549318a4cacef43cc9aed33d157d320e55a8ac715ae320c97e8515083e4f24736893f1286345c6278b3119ce156431c80b901ce06d408f8876a6332a8c56c899114322b249918a5b156e285c96b94c9127e345c6278d33107606446448b9f0cf20b4498c47d5960a296c546935d0fa930f661e8674aceb0c0c1808203071e4f545a652dd95b24c8c97492dcace734cc6178abe9eef55c47bb56718f2e58caab8c24f18921aac2bb94c50ace11b421984312cbe192cab8897eacbf25644a4421d87e22af2083c6ab049e15dc2b3843108665314b23864b08da041c10e89590d9a1b4c1da82a9038a58fe13a827705d9544618080e72c7d53ce9318a4ea9a353cc5544f779892544452f965f161e2c24392936115ee341448988ed1a663ddc32a4f0b95ba14545878a2113c2266455d83f1083e14048a294d1117217f43008899112e2ffc5c78b8d0ca630bc1338f0aacbf544452f96472a1d5446624965f26c254444b889f915462a8454c8a97263626e454e94a90e4a05c43ce8601127e250c6278b310aae0634319566fa1e62bc2a88cc492cbe4d84b378af315e2544452a566f9892597c9b09611127e23b432a966d83ca0bac17380b906b259a4b35964b14a22b5cb139262acd72b1ca888a4eacd32b643d28ac8a00f0044803566795b22ab47de8abea3432adc50b83f123423d32b2fd65f1496591cb32c31114f9597eb2f966394aa591ca81565f98921aac127964729b6542437583611fee19ac49f8943128a23b459887f918c65664a75965591da194c1f58d332b46145441d82c905a20b3c4fa8a4920d61f8c15a90a3037e3be41e4564b8b9a3d3449f88ed1a2e2fd4673952b83ca32f2a79d52b154531863d887d89893093c352869f009a31243e78c61153e295ca799659025e591c5449019062e28eaa79cc61049e1f3c7c98c6116023124127869f0d4a538cb01824f0f9e2c0c54f9313a5da460a630cc49049e1f3c352804d0d3e3184a799659274e2984b238a9320324c4aa79c24f0d3e1f3c6308af90d4a2af456783f1162e29842e6964b14f607c419194f3148a0c2c56f8ed91525592e12787cf18c22b3c58b85cd0d3e2aa43528abd2c9624fc5f0564b959e173457c83f11a2e14dc05c950098c3312412787cf0d3e1a94b258aa715765954b2c8add083e297c097964718c22a42b2ad64b049e1a7c3528aa718921f3c09796472c06528ab25cc49049e1f3c35296552cb21a7c352965f1532292c54a841f0bfe592cb30d64729f1592e53e964b132d597e026812f2c8e40644bd565d949a596e1938a30a033036c2c09018acb315ccb194c2387e20ba417380b903ca308ab2bc1d9007d5956127869f18921f3c35287972c66593c54e92e72ca74bbc8c1564f8d4a1a7cb26812f2afa591c1cb83612ca2593c28a94daaafb55f4aea9182aca30d841cb8c552c9f25f450289c516ae2afab26ca99152e2a54a54964498c33184b25cd35199d3e1e7c38a50ac07192cb239603191e16dc2d7817922c60e2c83b5633ac6615a2b01c64b0ade4f14324846d0b62256424796030be1591e32595012213433c32489589893093c34f86a50f2e1e0c0718c49153e295c5778afb15662c041b0831d2a6a29c41f88ac5064e2c7c51d4c49849e1e5c88486a518922a9c58b8b0915764e746ca894d1a6633cc61784130ace2b72624c78301c6093c3cb91090d3e31242a085b92c8e298418e8a7b163e59261938a44ac8f591c6db89391762505ea2e8737282d591e7d584131b6e24fc6998cf329763a0ca8d4ca1994230baa5cc3f119a550d676c910a9893093c34f91090d4a4de48c79611127e24e44768d3317623124ad19649286a2ad4a5c9056a86b591c5508a15190650d45ab564995e250f482b564787e21b84669ccd3133d59162ff8b58a31f2b3454b8ac715862b3c8a186e1231d590e1888a8aac830064086563f9f8258f610182fea8a3514454b56338ace323c23655df95be1cdc56b55a7a35a29ea982cab50e6e2af28efd30515f1450e5638737159d44263e7824e96fb2a7c5778afb16021b845bf8b7d1fed) (ReplayFast.packedGroup 6 0x593422c85831f95593658b8a931d8259327e5cfcb2d015a661898a429f97594c7e591830bfe528e1898a349f9725b44fa8a83233a3f2a22cd6912626116416494a32d2f2be47608abd07e2411aa51d3132d221164164839729465a56abe965307e2411c1b0851512fa28144e28b56ad232b345678abf2cef17fc8c15313953e2c049898b02ace3467462d564d97c20b247e9562f864e28caab8caa92a17593454e4459952629fc5419645150d093e97a9178820f093c22c81070bba1e5c2a285b10a8205d40718b392a3d041e12784590f96041a45cc41f0a0222e2a50cad314d6294494c8ad6a5bb29bc36c8a7298733414523465d803219742db4107849e041c35196710d3e1a8c61c9117a9623e4c9d3872d025e2a645258a95083e140488b4c398d461a7c694863d25ba54145e68d9114ae39ac15a8c38979b2e445e6894d1d123654a5053d98f5a4f6298bc12f149629f47c9952d29614b1e53d8a6106462912909d213159148c69638a6ea23f29ec55e8acf148a0fc428080c30382302a021cd171812313c59885330086114a3d9c72d23824c5c9188e530dde1bb41f88501223e2a644be8a05138a36544a6894b11da1eca98bca6b19ee299a918d1c121de394e54a8aad2baa394a8e0cabf238248c2083c1072487465c097831d1495484e56c92e925ae490a823cf890a5d3fb6526831d14cd3cee53d8abd14c23b047ee40439d8e18dc05c80431fd9041e79d81072a193cee0838aef1606093c22c87d115fa2a7c52b950b2c8e4bb457d8b910db23eb217ad21305aa0bd45588af925de2b0c72f8ad285eb411c56f8abd1d822b3c54983f1083e14046cf8f3b112e2e3c17a933ea08f1cb49878a99208e2a52987c72d1b2a25344768c09189e34ccb1095a3246219d433b8c21261e57545568a7f262e3a92987cc0911da0fc45c68f5b0ca6099c0e582c9107e20ea909c7d115462adc3e88ac919fa2b6446092e90819395eb3f82d5261e484c36c95712cea039c72b86d91b2a25344a588ed189e34cc47f865b2b4648c433b8b8121823ee411986552baa2ab441f8556aae32af48778aceaad3145462a4e5795322a5c54a8cf78bfe451248ec5d72b69041e12784590fa21aac083891d19ee395ca62857708da159c1ee84e7093201842f0915f0b6133de58887d597221f5248ec107049e1164a858cf71239542e12784590fa21aaca1a94c508da07741f0965e99ef1f44b3f933519ee542c4ce89e5144a2be456f8a611d822b3c58594f30db2079468282eb05ce244c05c800b11da345c41d8ce7177a127416885cf07d641aaa85c7d10d56160c6ca894d1296253c6278d3311fe368c33a86770826080c18180e726d2542c5278ec714a1542e07382b51a0a1de436b84f501c611c408d82e90f5a002c263847b2b963b1cb175369958e3b1c56b4cf7a66a442c0f28cf6a66b2a645548a9d14962a842ff82b50db2379a67bd33514c2295452c8d950db233da99ad369266a53caa81c6d9196553ce58586d91a0a3ebc32a53359b2a253c6d18d05064e1b6451e491d849e116408387d10d562a8c5888ac9160a2e446ca894d189e34ccab48cf30406104c181891d0aee159a48ec0e71d8e2b62083c24f08b21f44083891d2c8e395e72b8aa9149654b453e4e57855e395ca82872d266a23d454153358e5a17fc7d642af94c23e1c524872d055e365272bd5031cae2b7ca968a829caf1bbc376831115262a044b689f5136a1cb41cb8d950bfe14548e98dab129a25441028425189e20ec5988ec70156428c5a2491dac8e542222cc91d14ae4cd422c891d14ae34a4a854459923a4cdc48e8c491cae1aac52b832708b228ea932c31d14ad395e48e9337123a093c9328a571cae2c046248afd29c61404a798afb0db61fc48808940a9e718f49325461958a2c04a719102a4cb2474562957115aa14545808c4915fa2bbc37594e30f3a24fc4768d170a6202e49328afb267733740b4526594ae591ca854c8394ea299c99c933b14e524761278c8318921a8cb3b891d161e2aec52f8501056a18f49ee8b091a661c944898778923b093c6418c490d46247431e926528c22a8c525941b15415186b3b926506c64d3418e8a4d14a22964a308d2ea4cb29d484e92649ba7374ca79526594ca291c9328a72acfb3b545845551860203fc182534d863a296a931d263148d320e48e8c832cfa5544a784c83923a4ddc48e8c832d1946a618e8a5499072474a788c49123a320cb48934d29ee53ec12782f10dd615f422385271fee5a2c49f894111da34cc6d1828518c62fd46a386532b4615042a385b923520b0c45b81ed1076147c29087eb00122134446821107ea19e4253854f1e8146a65238d050e4642743e483b123524b0c5ee5513883e470460e4c83923a312464193f927ee3df4a8994f70dd63fdc49f88ed116e3cdab49ca4f06162a02b48cc490d55320e641824f123a3124aa8962aad1f00444585551849e59dca6285770212042c2b3843308624554aa883af1e1958ae35593772c565a3652a831d14dd58aea7794f729f61bac7fb893f1282250c4768b3118c62fd4329959907d65a2c142962aad1744ec535562b9a66568c627851510760b4416182cf148e27c43f18b9f20da58ac593568987e22d0ab43c5b10b5e323c9e2568593e616bc647864b0ade49a401e54b1a962))) (q (q (ReplayFast.packedGroup 6 0x2a5455190f32cef18f45504f3387423f2c3e7964d0b9a535449f863d28163ccc6415667858620eab31ca7d2ca70c44525564d9f960e843e78ac90c7a4d72b25c31d149d50f63e78ac89f97041c42e936d1f960e84a1e947f952e52a454c8aa914ca17fca30cfe11de228baa1ecfcb025d4f8649f89391762505c760883aa79328d452285cd2ced3f2e1d0943d1f960e845328ef128913f2e3e783a1287a3f2c778863d06c252749e488db127e250468b890327c2518453a8969136228ac5358a73213a07046738d69047208cc31c86330182180479e546185865a52a1ecef126d93f2e1d0892f0b063f2a9e5ccd70f914db6aac91c3a38616c262fc0872aba1f240d485b10b6e12dc62f51a18b9a5352785ca81062628ca621c41309ea11ba1d0cc4315ee2b341d081070f32363c521936d2d05363e580857b0b063c2a621cc430742041c3cc8d8f15de2bcc9739405127e34cc8d0857b0b062b4c5588d2f2cc62bc28d0d2e7280a250c598893f1a2e2b0c5798a39038218e42808ab12ab234f456993cb19cd363e62181070f320e846c7857b0b0650f4b33964b234150f662181070f32160c2bd83a1158a2b249ae93fdac8e536a9e5c5b10172458c8f982e8a6db4ff4aac91c38b6e458c25b91f3238617c26c7d4970b9a310c1d081071e9a24fc4768d171b1e34f4a1e916323e64db4660ccc117e94db62e68ab7171a467ea958d769b1f0e84a4b85cd1e9a24fc68b8c431b1e1e3cb4d95590a6202e4175915784f247cc2d84d8f8742525c2e68f4d127e23b4621883b264614545fa8a3503ca0c4c8858a829887310c08383a11a7a58cc2bd936d246217346c7893f28fe3ef48cf4d8f91da455c18f8a3f1b1e28c29b6cc4316af29a45ab9291863e28ca621c3a1020e310c57e8aef14e22b5418f9461147621745594c438742041ca7785cd29aa250c598893f1a66313c68b88ed18861e3c9488aa3153a29945fa82dd0a614a463c785cd06c20b0c16782d114ea29bc4b489b113e2455c53587990b0606443358b9f14560fac0e087e30c6618045934c438b9a535449f883b0a2a2b4c535966710ba5a521d0c7cf07421f625abc10701ed21762c1879887432d5c9e583a114e20c7c51d8ed908b30c2454443a1a7962d5c08383a114f20c7c07b8a4287434f2c5ab83a114f60c7c5228ed926d90e869e58b5708b2041c1d087990b9a535449f8d170aee15ec40b9231051e26c44f88a6514ce0e5cb0143a1952e25e450089c1158629a416183970b6204ac621929110ce217437a86f7129625141d089b2a7974f2c989d4e326254f2e5ab93cb154e2b3458b8add25ea29e4b22c5151c8326cc720894aa7972d5c3b781070b1e59149e58798ac8b2aa45678ec114f656e616185cd1fa632129e5d57d0b9a4f2c2c196452ca22992abeca9715862afcb4883610bfe174c2e891850dee3c6a5abc45916ae2c0458194e3287646c449c8bb1182a50f456a4b5788b250f45ab55599b160ba4175936f2b71542e13c8064a87b041c3cc857b27f92d5e2c78b57154e26644f08a21159a2bdc58b8add25ea50dc28a89b3129a252c4a88d17189e20ec4338b311c6a449c2a982c9059e0b4485180e7084a109c548830106061fa43f382a3106220141dc8efb06ba06241a0822d10212d5e083858f16ae52a4a7092e70b9a174c2e88acf0bfe0d848c286f70f323c6e4bc8a01193e20ac56794e10bfe26cc4a58867129a313c1cb8f1b0b06525a78dd4e12b0e523420f878f1e36156a5abc459020e1e645ab93fc915f22bc28153fd8b62362ca804b57ad22160c9e5899d13ca28945548af915be3b0455e964d06c2107c5ab838f2a214f2ea85943d0f1e55f26c5c0b302ea038222cc459020e16e49898f930f32458c8f985770af628ec9fe8313151114ae16194d506c245bc49f88ed10d6196429582e288b3041c3cc845922c647cc2dc85770af64f2c54b8aa7153a2a548fe90ed15421b5c6c5828f14c9362e324864b05d22564aac8d8aa79704bc22c857b0aee458c8f9965327fa4f2c58b899d13ca289457c8ebf157a580e1b08b56a797458c8f984590aee15ec9fe897722c647cc22c85770af64ff4b4f85772c064f2ab4fd16323e611642bb83972ca616e41b08be1231a24fc49c87371a2e21cc40b969b067e04acb4f864b0b6e323c24a856f12b241e2b4fd30513aa28545ab569b8f1e2da65b482e8a7fb0ba40c180e1003249a4084895f08820c0c15193fcaca711642bb9603231d5946b48897113f22a645548aa726362a742ff919d29aa1ed460a893f0e860e7468b8c4f13c63b5ca16cfbb0aa511663b78459020e1e6222cc5b92d221164b28897113f22a645548aa7153a28bc2ff919d1fc250b48bf56518b725a44a169645a58e55c416196952d2d55c6535967714f150b68b191f305d20b9c0c1942d01c111662c195710b0616e4b488459287a1e3c161965114d629bc53d964514cd59462c1916323e616e417482e7017204740668531060622d468b81d90aa224fc01f824f0c925842abed57d2ca2594ab48d691152d0a3ea248fcb227a535449f8d17102e0c7c4d48a3113d229141479182ad2f2b7497a8fe114855a56a6a893f1076145489a543dad225a5cb48969b15ee50f4b4a569bad225a6c56e92f52d3b2d6455d569b872e5a527e5ca33063e29a222cd6912626) (ReplayFast.packedGroup 6 0x89e1f8850103820bd2053c72d1b2a25344a88d331662029cb488a38814f1cb46ca89511662253c6d1894d1a66302447682570b1e3084b398c1d2b463dd41f88501171a34dc20e84530ef2181411380a693372b1451990c70e5a070431c8c0f1b292266070810722b6010c45c863d1a7a591cb19857b2b551ece1d080e11172041c8ad80430c7a34f4b19857b0c9644d45678b1115f22af41f88501148a07043d989f30b5e16c447180b523211ece2dc87ad05eb448c6054043a26a03848ad8899133618f46f082f5153e2b1456a943b25da2acc5778e5f0a0214549ab83f1129a010c4a842f5a2b60e8407091351132266c31e87b32c8e378467b872d05aa36544a68c091a663e1479982f527ee0fc469c8f5a9f0b1cb453f8ab111ea4c3a72fd15b01c244d444c899b1bc218f43d987931f0a3e4a67bca9715322a5467b8a9c9bc34cd457e47b39bc21ecc8968a9e8f674db43d98ac325de397c5584de1a42629d24cdc10710ba038445c863d088e226489a915b0f26266c7c28f93153e2a6498d8a2f14fa1cb42ff8de123993e4e9cf8cb326ae2b1456a92ed1512253428a8c4f29353e160708d2b8c7a591a659d39f1e16528c3968d9512a61fe44a88b31129a253ca4e8c4f0a2a3dac699872d0bfe3b1c85285cf1c8a154c0008427084a4c4c0e08a0f01d220ec1678fbb0fce0ab4142880504d20f224cdcaa31322276457e8ac926462b6451f92e915e607044d9894d12a2345c627883b166238d42a982cf05a218dc69584250fc601ea45cd1352485226689a80e122b62b7c5678b03133a27945128b110c7a2be44cd88b9157a173c2e5841f228a0fc46cf85fd0c02226444b8bff171e2e34329933f1fe630ba4cdc10701c218f442e9135148a03844cd96472385266e89a93a681c3041c4cd80f7133604548ad9135020e03843cc85831f0a2e447c991c119664b865778ac515fa2bec8c68ab299674cd465992e0a383190472bd0cf1b2703ec3534cb3a66a2e448e08cb315ae2b4c8c68aac99674cd48e08b911b2a253469983970a2a364c6978ab10db232cc72b533595464c8c56c8ab7072e31527c9d1351f26266c08387990b06456c89a9349022a3e1499a812f25c32a6455092e115293a561cb8d951d2a349a99acaa305864cd27c2cadf160627945128b0b16222af4392841f1a5e14049dc8c3d1a6617f430089131f0a0ad41568c2a81c344d4070915b2a0a2e44af88a9f131227445088ac515aa2bf4a1d92ed15f62a246ca8515059225344a58951189e219c5988ec70aa6429485180f301e216c4095833f068a0d7411c823b100a3a1c21087e6abe3041c8ad913513365aa4a82544999fa252a99ad323160a4ba472a499b81c24cd4a2485b10b5e266c8c8c569232215baa24d33501c20e848ad810728921e642d885af1b16453417582e90cce002caf890c4ad470c9c5285335a66a03842d885af1b160f8432681dd05d54d66a4d8a88a3870c4c549511789721c72070c3a122b644d408385b916a61eb488b80e12d4a03dcb51935923855a963d68b530f320b9c17481f7023a433a9acd6a5172236544a693592d562b545448515059220eab55d6a52d5321745e656a7929a345cb4d56a590ba22e2070d11707421eb45a980e12d4707ec17340e1a22e03841d056a1953e5a7e53e88f514955a460e086390a0259ce60e84130ace15dca9f55ab947e55ee1898a8c81c31eb42f182e91a4a0382a51d4a3150552766ca8951166225346998c4f0a2a17fc76390711c8a18cc2a9800109f20704989ca3b145a4bcc33b5117a2b644d4989933528923b647789116a89344d4a0bc12f27c328bc1938a4aa72715dc2b4957b0acd4db656a87b315a5484e55182c3242522e656788b916214cd68ad913528f54c4e89a916ca23f447c58848b995f22b7c5818ec111722af28e0cac5159e450c8e047d596221f5457e51c3a66a2a8a8d8d359159d463636c90eea2b71f441d051358f960e827e5d13514d5378e415813c9947378c55f4b57a58e465c4b38ca3152d11661938a5687430e8422c81070f3215ec9b643a188b20e8408387990af62d5c7e5863d1936328e89792c70b9a535449c8bb125e21cdc651918d28913f2e22c81070f3215ec64d84590742041c3e787990af631dc8ad949d12223f2a8adc63d07413f2e9d4831f13852d5e5ab84588fbf14843ef4f338e5a59ca62fc30922b5116622c83a118be3ccc31f86412386245c05a93189e6711649fc4c5f88b24dda4edc309152111661d089db158a538c56a91b1127e345c67380b91f962acc62f8afd0a021164b3c82e91e370e2c0bb91c288b32b548d88943166218e40e08a3b127e345c67380b9127221cc54f8a7108b218fc32088c701f60c0405b838f2b55116622c8a7098bf276c3e7931293b7317c7e583a10c7a276c54c8aa90bfe505c5ce953893b7041c1d08fcb1e6618f462f858f0f32161c6d385cd13b62b7caef918c93b7173431f864123863c6c3d0969f13b53c6e2e6893f27c2345cb4d8ce726de05dc05c967900c9369e55f8acf15560d841cb85ff282e31549c9894b0f1e24e446c88672d22369c73a83651e355a7e1ac964d819a0ba2799cfcb18be04bc758d4a915322aa4a6a85ff127e313ca9c4c5f87421f3c799863d18be470c96182eb05d207ec7584f3387423f2c3e7964d1e66)) (q (ReplayFast.packedGroup 6 0x2b1456a8a9f0a2a32cc0168b03199226cc4a6894b189e3b1c0738301252a2a22659cac5153e010c2f98ad5280e490a157c0430be60d941578a9914ca4c6c54b966319662a8c6d3802d15523324396830101ce416672e8ec69b4f010c2f9861b0c3a472c1d7830101ce155c3e588c1154e52a45e88d2b299132ce54c8a9726361f4455394a90f9e00b45548cc90602039ca128ec6991b1b649cf42af86ca369c1578043191a00b466482ff03c2086a50fc0e720b22532157d4eb06ca369c64685151f0a0abca828c552a7e1ece778897a855f0d940218da70f66323450f8f850be64fdc8bf82af286e32cc3258649129203344c54cb399664c52a1bd505200a540c47a8a8aa2ff2c44a248ddc943f14542f98a7b143e38e48bf4c8d8f963232a16c6d90e4a14546d58d05084a244c48c88ed10762cc4662865505a2428c836542b96da2d32646c0430c3a186c3d985f3191a50ac56e8a7922822c3c28a83af05fe0c0410180e70aae23145b58b4d1a562c22a15c0430be61ecc646942b14d6538456c832d127e250c4768b3114a234dc5568327146a3bc456996470dd659b45fa542b808617cca035425918235d65db8bd110ea35d4b4d54078b9a14545f0893f1286345c627883b16622fa40c88ce71ed63d1416882cf214618cc5a581c127932064063518593363eea646d3f9191a4614a708aad15b20cb4987cd571a6d461628a918505922a3498e8d9b14fd461643286511272107c1fd4c8d8b9a53aca848c8d1de24fdc3758f4d06c201e449f8943128a19ac01383f316621fe4b2a4c8d991a28b4888cfd917c1323628a82c910ca24e464647b380861f3c3e8802d199217cc98787b30602039c8c28add162e50dc8889126a30b0c0407382ff230a14549e4855711822f441fd841f2a214f2635287990b06268c9dcc1d904351ece2f993b90f664db6352885c8f673e143d98add162e55a455d47b3a30a1ecc164936ca7735a049e491850a2a23dc9b6ca93263a460a987ca7b14f21734ab84da780860d94534930f1b4e1f449b653818c82086a9b6c02d19922b2456783970be6361cb1e8acf072e2b242f9918fa17e361a6d3c7d90b1e463c561863d0d3e2b343cc93811b4d463e5668acf0b1e193cabe918f2c9e1e62987d36d261d4e7e68288f11a714db63e7936d158618f4564935d27033bc4a4b536d9592193c37593fd2cd54d5e8698cc509090d961b28f1ea60f2e742064187828e061a3d9c5150f2221d441e894b081a26cc55e43658f660d9456a8ac50a2a2a7c2f993071c822c0a983cad5153e2b1428a95b924871f2c580513dabd62912295c011002a4c1a1b2c7b30a560d926c7c7cb154d0d961b28aa705aa1f2c921452b85aa04bc3d9852b2c960d9489e8d8f0f962b7299fc7252319363e28a82c31b1e3bc43e58b0f1576107c31e967c9b1f0b543e58d8ea66b004400a801311a1363e57b962b1b1e1e6289ec7b306ca1f2c89e5313863e28b2987c7cb15994c1e009891e9af71c94563452b8f660d9429587d1154d14ae3d9852b06ca17cc3e787d115ba591458b452b86ca1f44566436586ca14ac54c8a970f3652a42f990a906da35ec55194612a8d35ee4fc89b922c22a743d0893f11da345c76b84fc8a570d943cd85f32c964c3c295930715b253846bd8943166234dc758cef1155914ae161879b05aa56e499185150a362814a708d7b138a2b4c4a186eb0a564e0459895f886cb1e6c16a876f06ca52a43e78eb128fe59421b2c5f30f9e0d9498391858f3653848c18ade86cb0b0c2f9858f159e280455f8979230626cc8c283970b7212c42e9894d129620ec5e888670a424d0c1b2812b193e16d441584e9027a0624315530f85861e6c16a95b90a2a5384b4a53078a2a56e294bc51f084a194292ec0c50b9e14c292cce351f8e200c74980c50a613f1e3778fc68f670b543d950b78c7a2bd2859c039216d0b6628b90b2804b009416c48a38046228a83dc49120f54926085925882b3005c0ac43a3802e0e8a82dc5dd20b500860488020a4770ebc93751458362451290ac649280d484e28b923aa00b1dbc80250b79c8a574a859c023216d33de0488cf6a0d73914859465b8cb641aa8f0d2c32491470ea1585408d971b2c0324e898f623a22208c151082141ee1d6907a9ccf14547334d078b06341a641c67319053e2e01495ee97e30b0c7c54159a42a0562308c61117e131462138c5087a317741e851738c7634a241fc025107d416ea2a8f588fff005482d402180421ffa8add15524b9451604292969e433bc479050a98b9e42a24ebc06313ad44d629f951ea25b16ec8b951238c2e478275cc2171d71423e2ef96009997017c66550058ce659fa7f9c2c328e13f4e98389f29f2706c4a124f8586624e7a7aac4a12b213cce250900487b30f64847405984fa0162757c803193e2c9c1058b4a9cbf3d541fb4de19d5e20440f587e699ef06ec317942c9337180445cc1bb0c65082e398820b0ced22663978b268f67010ca2043a187361d0c3de42f58e76083c33b42278bfe375a070cfd329a9029e1908a688087041c1d080e1008622e431e8d3d2c6615ecb2396870b721eb444c80a7152e28bc54a82271539029e1d0913501c2041c45c863d008634f4b1996472d0e2d4c3d688990b721ecc2bd939f13365a1c2dc96330af6029c5598aef1476) (ReplayFast.packedGroup 6 0x1d8c6d3441187563c8c1d680152d1d01d66278aef141a2614208883b00ea17f416287e485bf0abcb25934d0dd60b7c8324da7810a18746c991b285bf1bac47688b714a2173468b88ed0a2a0b7c2984d93892a4b2a65cc6492c15317630d802b09261d6c59a85b722c659ec5a3c34d0da9276e1d596048fcb154c7768fba8a5b30bc33a8e9d084a0fd2237c5151b56109c46e8913129a42941d09073101a3dbc64f441195e62bc44b98cb9170e26aa16fc2df17e90e561848a8c855f1f443b7879302661f3c157839513e225a45388a6b14d229bc53c8a7b233a3054672838f235a124c40990f702a238741a84395855e1f3c1ca8af7159a2b7497a90a90a2a2c0451089e113322c5c2648089010e1e4c099858f1b2616e42e593cf10264e7458487b51caa25344a582c5058e313c47f8410872b0e544be8a05138a53845a38abe872b1f3c3f282af0a5a14541ca92ef25ce32147f0893f1472345c62781912c32154c1f186a50a12160c209846e872b13243b78394902719243258082872b14542e68c85127e24e468b89e317620e52296c7cf0fca0abc3c98133158a2b0c29684930c96192404190f702a216e470e8c8506a224e41c78c5c855f1f3c3b787930266204c315802d035606bc0d88cf7055e298c4f8896914e229ac5348a6f14f259c453d42af8f2604cc3e78813005a18ac0d581af036233dc2f982af13b533de8a38306855f1f9415794e1190a24e45d88c5706022a0a157c76f055e14546d3851519ed0abe56282af0ec64104b4948138f9e1dbc3c98133102627c44b48a7114d629a45378a7914f6467460a8ce5071e46b4aaf864b0c922332409c7cf10262bdc5668add25ea42a45808b170f2604cc4ed8d930b722d846f0894d044e2c243258649122d37862dc8b61159a172c56e8515144227844cc8c4f13c620ec8938553058e039c2128b4b193e095cab289172ae60c026c9d2f515ba5a5c5ac936d1575204e4098d9312fa28144e294e1168f2b4c642893f11da345c18f8a3526da2ab41f890ed198e195c37b8b469b27204c3e787e50a2a364c9778da7a5ce3f7c6428a39127e250c68b8c4f16620644b0c85530c620f8c35285831885364e28a876f19ef33dca718c85127e24e468b89e31762281c1cac1911dae30541f8839b072933de2ff85cd0a2a321449f89391286345c62789e317622cc440b8ed7074218c467b863290271f3c3f2879302662afc5628ac30a5a19246c9894b17a232142dc8b611025364e60a838f2abe192c48f48138c96108a3f2caf9159e1734642893f1a2e4b3c18f83f1148a4db455e466b9dfa2cba208c553084a1f9c4528805090a1b9435d42af855e14b42e68c8516b224e42088bb1074114b68a18ac706da33942268cd0855f4bbc9738af1055e375a208c5150b9a17fc6288365058a0b1c1cac5ff0b9a1454642893f1286345c6278b311c6a06445f48f6b1c8a1f94adf436590ca395449c8f8086bb450400891290a560054009925f216222c400f803b2ce10936042814f0b6216dc25b8e1d22c617c41aa81830822093424c801b04a1093624a824d00fd0abe2268c8484b35794569422d859238ea099c2af154a04cc56d8b15294e2bfc5658515072e26cc4a5894d189e154ca438ec701ce254459890a312a61fe468b858f263210944338acb0a2a277450e899515ea38d443a82d1059e2d2c3f38c9f105e0d7477d834104b208b41e481bb1f7504ce1578aa515fe2b6c565866b16261f34586852d290e29741b285f30f8a277450e89950602039c31e8133160d0d96157836514ee19ac589852d290e19048678d932216419c0fd8b530b6104ce39282b50a2a36ac2ab8425118a313c6d18b6b11ba34143bc92af1eda428c25586df193e3cf45a581bb072a04cc409452d855e19ac5898da7055e0d9453b87cd0be6521c552852d1bc237dc8bf92c30b6137de5a987ad05ce07dc8844de18c962522296cadb0c0217f457a8b0d1596145457f89dd143a26542c78b070e4a1b64296938907d629746fb8d051072244c1688d331cfa2d32296c6d915fe1c9456d86010bfa277450e89950b9e18b43ba8913122223b468b8d331d4623fc3298655169a0b445c083eb0a5a0a246f04df78db21c945af8903050a3b249ab4da7855e0d9453b8acb154a19ac58987cd15ea2c3457f89dd143a265456d8da7151e3c6c6fb87c5127639261808f0d0c92597a6fbc365055e2bfc5528a77159619ac58987cd15b6265450e89dd161a2bd46d38f1b151e2b2c6fb8e490b724a543d782e70e12192c0ff5295ab0a002a8bfc64b28f9392655282cf05a227744ca8acb1c925a6c00587ad2b09392628a88b5176e154446d8ea50aa6266c3198425038239226fbc5150f22194441e8b3108263a94073830306020a8c1d88ea11c2a137c27a8df70c613c6e5658adb143a27745868af5160e50b452e4da78a2a0b243c88839252e19445df883d16622d7c5b584271c6a3a9485180f301e22db475786770dde1cc432a81eb1f7519ae1b282af15962a9456d851514ee2bfc4ee8a1d132a1e6ca0385cd17c217cc2fe8601127e345c751819119ce0b4416780b90cd62bd4b4d96791e3519ae2e68be112862cc449f8d1712720d8471a83f107d64a9c3f1881911562c9c33585030c7207040df80c699672a2c1898a3c855f010c2f98365055e)))) (q (q (q (ReplayFast.packedGroup 6 0x433417481fb1b164ed27f0c0750c7a2ddc3868fe1158a2b3c5638a8118b625346998ef1217e2aac20f8bfc9fc32ddc3c9813300ea18f438686270a2a3f845818b17152617346ba88f31de22984a488abc9fc32ddc3c9813300ea18f438686271de214542ff8fe120222c04a718c5b204f35d44a550118a2a0e6462d8c551296561c6ba8aba9fc32a2c54493c314fd1c3634f8793026619043cc863f2382161c38681fb0cce012486790670d4e4ed4a4490cb1376142c239470da19a1c342018bb89b530ad46f34c4ba71a23c46824b7780ea1e4c09986270fb11dce86590cd05d207ec06b80648c4f18f41bd864105ce55ac5ed81491c1501d603a968a855f0b5c299407580ea4cda0ccc5fd0c021fbc4548f330d7502861628e4280eb1e4c099807501422ddc39194ef0c4e312c0cc917706120db42e68515055e17cc7f087cf22763bc43d092d71b5110267509155081242c2157c7cf248e2a320ccc72503320c2415741998e4a1e4c0998199055f18f453941998e5e1cc439285cd0e4614548088d171812313c18f8ed71ed60abc0cc85570c7a17cc9238a8a855f0abc4f4419986da17ac0dd899b0332236c4728bd10ff21dcc8374c4ba3521c945f1c63d1611189ea77807501422ddc625902714f60c2451289e50b9a14545f1893f1286345c6278b31063e3b5c26e899b148a18f43138b0b083e1cec2f58558a04f1d043a1902723db18f48d650278bfe173428a8c851fc224fc49c89431a2e313c5d88b311dae3dac7638c57133639142f54c4b80ea02845bb8b170c7a4e725bbc7d10f962ddc588863d17212dde3e5863d20090f167da8250814301d41e287cb014224fca778b7722ee29e43b785cd0c7a50025bbc3c50f96028449f891329de2ddc8138a5f206246a25bbc075078a028449f94ef204e1f2c52f8b772a810f16050894d23da53bc050894d127e244c3c98133078a4964625850119ca1de415a8a60878b53bc05083c5129a24fc92ccce517c7409c58b43c58142253403a87930266312c4a68be324b20f142ff85d7ac9229821e2c31f129a244c5148a451a0a089c3de83c50dae28f41c784f524664aec5a984030bad496618e8a4ca3db339453d4c4b8fa22c4497482270f7a312c582467b8a0219ea5f1cce50c4d2dde7788aba8cf7289c3bc424f962e4bd48e640a1a9de01d4050824f14f6145462785ff1912299c52383271029189e7788abc849f34cc03a8c2f063e093c1b242af9de25882127c31d1069028605094ef00ea093c68b87cb14f206442e68ce712d226c46998c090c9e0b7c5238f6d055e28ac7788c2f14cd0abe0e080bb055e107c31342af969622147218e5f09fe2ddc48c424f8f964dd4050807529de345c2e68ed70a2a313c7b58191063e205c3c981331a660abc16f836517c6111c20f83090cf6093c8a3c20322252f8e3278e431eda20d67788a4c86cb0c7451442df884a19d2127cd33185e29fa050cd33189e345ca77851500ea1e4c0998331228e093c4d8896914ea29ec52387d10bfe3b1c7b68a790aa617342128ce7014218f43f583651a7220d2127d4ef228e313c28a807505be2f8c92c8c4f049d2f8e2e68d331de247b216fd4ef0a2a345c5f4914700ea0b7c5f187d1264d2f8e6278d171442449c97a8a4317c6297c07580e90aa63d142138e7d0c7a4b428a3d17700ea451c69987cf1de24b5c33a52659a7628aa92cc7d125d232247788ab6849f3bc412751ed990a24e45d88ce5185e2af216fc5cd063e0b7c52251a98f9e2c3a8a3c31f22771f3c51f5073938228044bc8aab218e336451381bb0c0218da768c76f0fb137862e985d1144d11be56686db0c7a2b1a157c6f109fe17443ba8dc720dd01d615780751bc227c44d8896914e229ac5348a6f14ea29ec28a8ed10bfe36ac83988dd214611ba839c425084e25a44f88c4f1a663b1c60c80e704062db41818a629bc337848d44e9b8bfe14546d58425084e23b468b8c4f1a663f1c74d925924ba3b1cad48f6d100a2c9c832c0ef0fcd3ec62e78f5d837a18ca1e2c94d122623741e286369bc344ec6f092649e3706ec31b4efb8dde3cf21e2c7bd078a1de26f0cde12c96145403a84fd1e363d742ff872d21523bec7b7c8dd1c8a11ba78dcbe91776308277dcd331832080c6278ec701ce0c2418e830314913b26aca88029c77107c6cf4df797fe2edc92c4de1855e4d32625c38f24664aec3248b53091e192c87b801c93bf3ec445b40758f9601d235fc2ad0eed13f601c8035006e3f0203ac2af0f2604cc03a8a7114d629a45378a7914ea066c53d84fd197231744b98f0289fb29d42e68969136227c45399401213a47b40b84075855e01d43ec42df990a11346724075855e1e4c09983310b1e01d456e8b01159a26644f08a2115ee2c3c28a89df16124d8416f87251202244c74e87770eea0acc15684f91bc218048548dab1012015c21288591152121435f823d1f66000c33b8c4b09f9378627c87250a2a2c9c79e885510f20314854925d177a3d5445a86bf171e3ecc5a649df98ba32e48a08973875a1f9216fc8ed15ee2c3c5848f8314bd01d615787930266163cb2582df15a64b9c579851506da277c4b98af120de016c49f80750f49277e62e8de080eb2bcc57889df1282250c6d189031662266c03a4de188221f948038cb99972054481047e5829e) (ReplayFast.packedGroup 6 0x1d43e8862715b22b4c36c837b05ce079432a88e711fa284c5c0838f04564352207c0f900ea18f4b2394ea8807345c41d852f059a0b2c80b40f980ea100c07c840f0fa21bdc5628ac3158e2b343e78acf044e563c4a546f7881e1f3c2018075081e1f443b780f90f2604cc198858f0dee2dd47aa8aef16062bec8288a8896eb2c5c9ce8c4a96b72be45438af725de3f8451c46f780ea103c3e880f90a2a100c3b7879302660cc461182f10b1e2d6c28a82d50dee2dd42e691710f3a35d449f88c11a2e3dac5f4819119ce0fac05c80a5129207241695051a9c64bb4813c6e11a853d565ad902720a217343ce893f11da345c67380b91b0b36141754b97890a3d545cb50518a2a266458b92f513c22c245488c5b273a314472a894d1296345c62788ff1c6a154c35d8425090a42b4452502796b6145437b9051135e1b842e685ff204e0be2828c51513322c5c97a8a2113c22c2462d8e550dca1b8c4a6894b12a2313c5988553214610948eb4c2396062c04a718d751182252c763905118292dd628a8999162e4bd44f08b09273a3954113894d1296313c47f8ec70aa61af4055842503aa0b4a37bcb5b0a2a0b545ba89af0dc21bd437b85cd0bfe263450a8d7516b2467446088db074242cc2a94b758a2a266458b92f514422c249ce8c510f6a395437286e3129a252c4a88c4f11fe2cc47638553214602ac2128805193e20dc45081d519492d6e28a8af915ee477c2e6902719c9103e20180f90f2604cc2c78b750f964d842078ac514022b0c5648ac7159a293c392939f1a0a2a0448883a904c9103e07c840300ea2dd43e593610a2a2d6c8c2840f0392308c4c489d114222bbc57d8a8914ae2c04a71923919aa0fac8b8894112860b346d18b310fce34144cd872b20fd308e8c29361184646a48bb851522760d6417382e903ca02e45fa8bbb0a6144ee611917722761e9c05c893f05d623b46c25185a6c22bcc57e8b0f142e28644c88b05151a296c44d8209127e250c8b88d3316620b3416592af230a19e28bbcb0922ee2a428d4c5cd23662a42611ca8714aa2bdc578938d0b9a5482208caef14aa2bdca258af0881f2d6c28a80f908061e4c099807516ea1f2c9b08949017244ec1ac82e703ca270c87e81ff049e0d3c0319163029e362c1d594cb0822005422282bf184600a4207858308e144ee89d8515235246cc29888b51a2e2e3c49f87a716124e3452f51b3a5fa17348bbc725273e297a5adc79302662dd488981e100ea1e4c0998b7507520c040739113040603e420187cb26c2252410d80b9054a0a749238e170be60d645ad9669161d2d6e5ad94dd0a2a155c5ad88c529164bf289ec7a515ed308e17480b9184614c445a88bb171e2d7c5fa93dc9847308cac3500da01a2bca862c2cd0fcd40365778af72cde2ac25bac7d916ea01d43c981331e230dec4bf4b7596ea1f62708c2e506a92dd607c84030f2604cc03a837b05ce43f40ff90d504f60e3c87d85b91ad62dd44a480b919ce22d45d88b8f1c222c0c5888b0b15264e345304e118bfe0d725bac40301f21e4c099807506f60b9c87e90d5071e35ac0ff827b21f616e40f290cf2a02039c05c8b749ad72b0c5648acf158e540c5274b7596b64ba467388b511762d7c5098af91ad62c2a509cbb12a4922f65b78af886bb2e443de424fa76a0d5403190fd219903e6509864b0f9e01d450987d108061e4c099964706ba1c840168a130f2604cc03a84030fa2591c1ae876f01f2483c39085f302a20eec00893cf1f6a0d4427185b900b20aec1ac878d16ea1a948068949017222f467340f98e4217cc0a8818901f238440d88f1106b2432c47480b9093a43dc2dc8b75049e14546268ce7083e22d42a893588e4305446dc87210b6d4036580969d15ed093e28a824f189a339c01c84db116a2edc2a888db227a39149ac8743101a22ac2819070989b14546264c4b96022c5c52f88f515212dd65678a81159a358c62d424f99ce22d468b8bb1127e093a07cc0cd01f202da127c7a1049e2a421aec76f0c92204c471808100fe0d72509c4030f2604cc5098cb90c921f2c62e8b771b4e10240088b7496ef32e40098f230fc92dd618888a694271e4c09980750c92192c36587d8938743f40ff8279078d1b2e1bd86cb2bfa48cc01f808100fe00f450946cb96a643ec38386ca8e43123c86544bf8e4259ec5ba440396ee1f3c201446f8c3a46ca201c793026601d4313863d201a11bc20186a322ee3ea432082eb05ce02e4066835906ee4704a4485f326ca507c28a85cd19ce22d445d85511b4634644e1446fa01a1e4c09980750c7a189c92c8ac515922b1c540846f149e1c9462544038f2604cc03a86271f52190431f879302660bac17390cd0f3203341bb85872912100c4dd8671097e431292cc641201a1e4c099807516ee18f431392591f53190431f90af003a235c48b88a71f52231a92cc1fb0f2604cc0a89489276a17cc30e835905ca02dc07381111d4a3bc446088c517a22dac9ee93bb0f41470689d87a5161e2aec6b68b08a3531e94548500d8f2604cc03a8b770c7a0ea488983010c7e1904353895902a2275c8068356a2ef2b14564935d159944ee3d28b00a02334145264fe18a2a17346c04b779fc201d431e8b770d3e1e4c09986412022018c31f87990b0e100c28590c5137652240205011a196)) (q (ReplayFast.packedGroup 6 0x192c6dc88cc88ef28c451e91fd1471094e1298d910f710aae2b38569191e1ffa129cdd705f1087e5488c8514c5039612985d7114e0aac129807501ca010c30c85f324da4c5c4a6894f12a223b46048da316625424972872d076a5a7c1cb93f71b0e3544209821f2a7e15dc2b5810d23b6005c4a4421f9d3a140481783f1171a52642298637043e0082155c8a72a0a229c03a950918ee0aaa23ac47708ea12ec15f42ab84a64b9412980e5114e010c2f9926d129e368ca9f895116621cb42808637206207045144253914e541403a857b114e039402185f304a64c5ca8482d524da252c47f894d1a6623b4a86872d2d3e0ed41cb93f7183a361c01c82ab2a361b645c095031b5219547dc8233107e08b2155c64b05550ed6a28918e8557494c60e42539de2229ca82807504a61aac07b4253914e039402185f324da54fc4a78da3009a144403a857b076a18649ee87d90f3219a4320863d27b21f542f68b910a021dd43bc86d705561ebcada83830702131c0e182530252256409353dd914e039402185f324da54fc4a88b31009a01d4a58857b0a0218dc0da812727ab03f4353491d8caa195c36b83e312394d961848a68a4a7104c2b58d2981fa192401e48a781ca01d445393650aee4f0c9ea910b1a520e8ca8081dd24a54f56497947aa78715dcaf6536580ea039402186190c2a4d942b091b1a3620c0a9b2c8a701ca010c2f980752bda4d9491c8d299a521e629b2d175264e2e44a2f894f1b4604bc94aca952062292a8d8cc0d0601229e03a83a3114d45d65309011863a29ea336c327145d039607287d88c4f01d4b119686897f16dc8ba85b0849f2c2453c8b0f2532297a072c4bf00ea0394692824f0af615dc3138b9125c2404464691b1117a23d43368a5b267e2932808c4bf01ca01d4692824f0aee189c5c892e10af64a5480885f30c2a1584a5d922d04060c1cab983a5292a1932808cb9125c240449b55295959235acaa5838f23af0deca808d8b06a140465c880750cda404451f832714b5404636c933f20222934489929911da299c32a91a983ca50d2336cb05156a28f452c8e6d07e219b481850118db24cfc808505190ee39b431b4c0f95e62bc451c8ab10382140460746278c4e2b3a646d1d71501093e25f80e500ea093c94a90510be61864086856b082622f46468b91235225344a78d331b4619d495ed31915f541462b490511f4e04342db85b1010e45d294ac24f01ca12fc2f68075257a4a549b253bbaa962b229b2cb0315f22c445308b0b200a4a64a798a7b03ca442a94ac075252a17cc9b2538994e62c144ef8a58a6eb0784183513f88ea0f6c89f5365874a0bfc101829d21aa4b545c8932b245a29c457e935da532295a9abc32714b1322e5798af11562295464592d19ade40c295ec56707be271c0f081e3247210ccab9956d069e09dc0e252958c2a186495e4f11a7aa33ca605ca73156a21dc51e8e6d07e2030c605424f897e039403a907f117a48e494a824f191b2c0c5888a9314c22c2c8028c8c849f41fc968837b1e220b9c12781ff0b5209ec87d52d197224b4445e531995fa295c36c8d04a6272bec47a8a58a52b159c21889c71e224a545c892d1a4b24b2e18492b98622291a94aca7b16062c445308b0b200a4a6292cca6315162a3494c8a48a4731aac3cc51d7a3ae2a2a907c7af098e48828ebca8715122a3499f8a7ea3a74b7453a5185950e2a2c36c8a8c8c4f2c0c57c8b11157a4cfc58540e5a30a190431f8627097e01d42bd857723a603942f085e316a600bc9108bdb078e1e5c137867081cb05445b090f70c2a158424c80b700c203928e9c8d7003a238c4638083010201fc46588d120be070428085f3181f18dc6078dd6a30b190431f8627097e01d44e38151230a185430c8011238225ec31f8641138e03f463b92b0a383054483f8109074a02dc1a8818101c946ce9898a62a3530d746c8835d1bae4fc28c2c5670ad2520427385b6a27745a45314da995162a346d48a48a23f123491050518ace15a41ee87ff9f4e16da25fc07520a2192c31e86490d9654c4ae481510e422f7c30c87ff0022408c12583c721960ddc24784bf0da91ffe1d283a70ffd42ce2b38c8f0b5d41467b99050a15b447c57c505180ea41449bb507f9db2040c73986152ae6433a828c8a702a2405c5ef83552b8e36e2453c64b0c9225bc01f88a711c6231c041803d010201fc95c830328d5405e3d69221091e43da7c8cc0d06053d5601e8c99807e0c0a625c57b1db2040c30a88eb0ad5308e7c48c9694270e3c8e9470d8b9a17fc3dc8b5519cd1bde7c88dd6881f345c64c40f9829217c203ac7930266163c03a82d501f22afc56a840f0f9e2b6437b8ad30e1a2b5c3e593612c4e538456e93a10fc224fc4a0807909fe13e44768da312060fac5fa8d05144626ac5c08485039a583a386c7cf19721f2c62e8b771b4e497a37bc0f90f2604cc03a86270c7a2b5c56e8abf29c22b5456c940b0db61fc47788941128628d44818b31038226ac319847b0be619042db863f02a22482207c0f915aa2afc3c9813315be103c56b95df0dee538456e870d15a6579466a86e106ce250449c90ed0be6240c5d88aad0d7a1edc115838f0732557c1ab8a83029e0c049b6810e8e1b03e437b840f00ea1f6438694ea8def03e456a840f15ae577c56f87930266) (ReplayFast.packedGroup 6 0x1da45b04e1b80c2386a5e0c0432286022432286470c86020c0a88b610b6e12dc5e08eaba2c6302e2f88251030a0f1a5e0d1430086191c322808302a216dc27384eb229a11ec31d8b610a2612dc2dc86430112021c8c7838f16a648841e3826f077649a43f2869d0d06475418180fb215a36c46b58bc11d9e3aa40618a3f147a540c5144bc19d562f048b68c0b0a5e13641f886d9156d1f961c7869105fa02dc17391e91ad602e43f28db19ad636c4755d3230a2a3aaca504db19ad614c445a88bb17622d7c8cb8bc11d9e3aa45c683f103e2194c98186d914b52f065e088b48ff70fc45de4245848a0d523b4cdb10ff50a9e153876889b31aec26c87b6a31f010c8c787d12abe46448c787d12abe010c34c918aa3832afc62d8a80a27b44f4569518b8c8a191c31d8fa511c6247c01f89210082245c45885cd0bfe462c3484ffb960a3fec57851b1886a47a28cbcaad156e33bc55a5195802a004c14751918c8a191c147518f8086450c322864701060544aaf8b611f6a2d4a5adcb5b158545de53a8a6914ce3b3c8c6516da5de322a8a1c7d919d6010c32286470c86450c2f09431057e1fec806804123d1450e02186430c8e19145b085af279a4034020914d23d143be3938ac6a0ff4b1c3939326a0bf2d842d793cd008200a48a68472a01b191c3228fa511c6007448f88b126be23427fdcd9f156933ae31d80428f4f244c49f8d050fe22962126d3610f4e33ac1264fe98b6e054462e4fa9a0ce0c0223bc47714853e066828a589e772c5c57b8b0f14be540c5844ebd891a131a6f6cc3914e9377e1608e389b2718fc320808098bb18fc320808298972b4c5588aef150e524452a4bd99bbe1ee2453d06706ad1f9679d8af88e432d8412482412aca020203ad1330c7e054487b84991f6a01d2313cebd1505096612c8ad488ef28ec51f819b147110465c88bd8843f03940a7955f0ec601fa072c085010e364a03ac0610719010e03a80e50c2e010c10f8577284215a4209843308621f2c3e7847722aa0eac65c8dcf2abe1c8c89c828f0c8247649b08359222609342088afd14ae2c0457d8d052ac22442208c67511e62f4420887a72ac24bf2208d177161d09369b0841115e5087e07287cf00ea039430b80430c4e1f2c1268477043e317469288a70fca03dc08687211752464414784ef0b6e07746e783491b160bb23f2c07501ca185c021824d0f96087c3138c5d191a1f946f648a78c4e01d4072861700861f2c10f8c5d1bda0934646879728423fa43f28c8f087225fc2db834929a51f969b287e5061229c23f2c7e506124ea23f2cb0f15764cfc584421f80ea039430b80430f9611dc12696870c4e417c1d58cb91b9e4d846f6872305424b846f985f1096e229c209867511e634cc48990d12ac2087c5664477810e2d9c1d687e52ab9093603a80e50c2e010c3e58627248e312c3918477193609347c08c5d09d64d846f693a90b5e38749c4836d1c2e08ac90c4f818c2e491c89c9112849b021c1264deda01a2b0a313c07501ca185c02186411bda18f403a80e50c2e010c3e5968722c63e041288fa90c4e38741e34fe98c2e50841558569087247127c0c7cb0c2e0eac65c955f1f5137b632087cb0c2e0ea4aaf95230c7e01026d4ca7114f629e48ca8a6e9683450c562498d931a275450a8b4096af26144e68a0d16810a3e020803d0add087e57b8b0f21de2aea072c21f008617cc07280750fa20a3c5ab869f1b0f03dc4bd4b579b521a940268b572a7e361c2bd8dec9c233fec5804ded932e2544598894b17a2253468b93f929b61734a02863307e206d495285369b5303dc69e8b571b0f3c2c4cb89511662252c5e893f91a53173469d95e696af2aa475f8acf133a27945128abd162e580c57c428f81ca0a3c3e88075043e010c30c86150be634ac5ab8d29221607948d885610f321a946c3937d26f1361e4a6894b11da2f44b08957507f52d5e34f86410f321584867428f843e45b45ab8075043e03943e8828f2786505a147c21f268e01d4694912f2462465c9c185cd051d2d5e07287d10c7a087c9a3807516ae34a62bd95ec843f039410f86a51a7a01d25bad5db06a91ffe9ea85688e430f841ef88a68c4f190431f80750c4e0104a55421f8e4201d410f847712f51c8603a821f08ee03943e8857b0f321a7c3908b7526f2549c5b787d50ffe43b437095188fab2acc9828a4d11ea29fa390c64b0c921c844a480cd271511de83f83a3221607747aa863f2a0243f46c58e10843f45d43ea821f08ee46cc1cc88cb14e2291cad38a7304121edc69a8ccc91970c7c1b24477843e1f5407287d1292e01d464d847714ce29cc2e691fd14de18fc32088cd1b0e054408491910b6d11de03a85cd063e321451d8a3d127e11dc39b8d330c7e190433a88cb0826548a10fd4ef01ca1f443ea807520fe4ddc2e68d290be6094c4a6894b1a662f447c08c85043e55dc5384d2980ea15ec02685670ad2323c08085b7029237b40e181288fab039469487d112f601d4324864b0faa232c18f8d878c32185478191c11199232e30c8615214e470446547d580ea192432596851c3a36e47f487d49a5301d43258d290c2a15ec325864911d6271c07e856a9a5301d42bd8d290ad135463708a72914f4f142db47218c92192c3908813010201fc82f47ff950e29fc4e790ec8fab))) (q (q (ReplayFast.packedGroup 6 0x3e0c7a446698752191c180924f20ce0f121c5c0750b0245dc7bd87990f961c64071854112c6151c2dc85db019e0e2c33485f326ee4ebc4a18b3129ee351c18e8da79a6e299a6a3cd37149919a691786690f920ec4343d165298e191c76f4669a45e1d7c34392771fcd0e2e03a83a92a2a0dce33f87c880eb496403a861717160dcc8d7939326a2492417f437380ea185c7d5857324b259641d483df29a501d63e587cf24b201d449a83732c8e192c1c5857d0f3219a430d861d0f8a05ec1828da71c2a038c36391870b724c9c9bb83e31906038c36b906f127e23b46a3936a9c2b151c94080b10601369e6d383f908d6020406781289b4f15042a385db019e19247c548cba0ce0c1a1b9c7cf0f961c6492c80750afa1e6407185410cd2186c30e87c5060a54541b9857d0f321c6407185411e1a481c8bb8201070e3bbc17f4669820e491c88981e1208901d63e58075119619a4aa148cb80ea1f2c91c954280eb232c31e8074990701e453748cb80ea48e492c864b0f960e2c3e786ab0f32232c2f987c52c8e320c7b485390b6a419c8674c83870e08043249097219e0bfc07380b10a9216e49038eef0dae1e7449f8c4f266e5a2c2ad841f1fd9232e3e792590f9601d41c592390d561e6432588cb2c8e3d94031850f0c92110c70a9097219e11b408286cd2c0e4552465d4390a7227ca1c5c2f1075232e4325802b1b4d01d692c87cb268e01d432088cb0c7e3d5406a82eb05d207ec33390890715232e3e793470cd2232c64151338a024c1203ad2590f960ea489981512abe305c30d951500ea4aac9d64669a4b216043cc86690a8e033c89981070c3618743e283050c7e3c340405133875244ca9a3c7cf17ba0dce92c8d2506e607849a353658c36187400a534784360a9482490cf130e1f2298bc9411b464c1657e8ba314ad4c0e4768bf4a5c3186c24985b70c9257ea91cc7cf17bb160491c417f80220054014417b838605ec0bf446f997211bc4668f0302a22f726d3cda70811378628088db1222404c31b863919b218046f052c78b021e6294fd4ff186149664bd917729e147c60678546a2ef160486c80db23e2160458f80e30f3144f67b486630da9407e32493ad010123c64789030a01b1524a3380df07c250ba755c66301c53256a4f85489907320c5384c8b8e32038a5eec61b17b9247e34c891e978332544a447598b6e16bc0bc95dc8a27010c15385130c3a0eb43ac86471387053c1d692528a270a9c3e78512923f1d3c9044513854e010c28982f11916247c4e18bc099170854889491f854e144c17880431d56247c4e1c61b249e1022289c2a70086144c30b861b203e1a5432391770032054400889c316ea0eac65c8359185a1f2c1158c8b05d602e4066949726c244f4aa1900d297545de15385130086407c34e86950c36326400a852b200e4cd4618801d0a02190c46b905f8db24304813cfaf1745407e15385130c36185c2f980430c8e3aac00c815100222dd43b083ab19720d6461687cb04560a74348863b082610fc49b949726c2054408880b7017244f480f900d2a85407e56b92fd18994036668893f1282345c48186c308f643dc2dc8ce724513e7e7e6811e9d570a9c289861b0086387664c8db18f82482264cc6450101144e0218bc10a26191c48f4c0babd2070a48fc0430d3a1a545e082a7131619147d29191003a247c04188b111a21f2c49083f122821454211805a9783010c153898b002e05445b080110b6e124c24487cb1d55262e1d590b48a27144c32380428abf3004b2e451380861914321863b1f4a0074020803f0052247c0408083200e1a44391918d11a2417c2898473097a0afa153c0431782191c32182a7029e06c492942a78abe0a9c3e880430d32190c32386451782262c30a8c0b00220e947cf4c0b8c8e191492a8c98931718ac016898b09c613c40a893cf078a458c15d901f0fcb01643c6455f854e1f4402186990c86191c5e085f30fca054460580890ea600b42af8691181a4a92645ce1b1c3a56023f2c63b0c8e19147d2929f11c6247c45889170b9a409a153c0430c762f04153869d0d0640343f28c8b0c2a555c8dd4c8b808618ec153869d201a1f945e0802d279e010c321869d0c7640340a88647178200b41e2838f0b721a0c8ea85f3060603ec96393271ad6322c6d8907f018645dc539507f94624d7c51e47e580860a9c34e863b201a054432186471782302c0168b7506b2010c34e863b201a1a043218bc10be61f941bd87970ad603f4963907f19164964a5d830922ed41fe83f94ba99173cec645526d96a63872605c3bb07891f969b08c0a854f2f0415384ed0c56157e2af8798854f010c31d86430c8e19145e082a70112185427184f1010605449e783c50b72144c1dd89c30fb21eb43f242a7a4da30341538690a4db49b4904869101024a9614e8c2ca4db509c1508c2d0101494e04283c49ac7358c3da523187322a428ecc30914f13fee7fd8ac6a32f2b6499185529817302c8cb879e878b0f141ab5197927e24e44768bb11d122b3c5888b0b231f2be48608abca31729ec549830d1489093e1278af6a2db528456c50efa1de2b22605cb1718162a428a1cab70e4e2ad279dcea915f1302e1cc8f3a9783010c5e086990fa2191c32190ad02a22d843b485b722c602242448c0aa15b46448c5476982a2) (ReplayFast.packedGroup 6 0x1e544958bd12bce5354b41400d8c8618ec0068617012e1d3c6e78c95001a185c12780970e9e373c33f85db240e01d4343915b0a1a1a1414d91910f1a09ec13e8d412a6d1a1e30b8089087a1e9c93486868d0b176c32286810932448a33fc097049e00343a78dcf0c2e16bc7b4941c849f025c006874f00ea1f3430b898b260a2d9c8ad843d0ade159c2ba8fa723b616c46f485b90bb60e2c12740978f16025c00686170b5e3da49a290bd2321025e00680970c2e19fc3af8769232119fe30b898b00ea2d9c3ee92090bba496204bc0752812003430b85af0b623da404b867f0d0a529465b467f8c2e0c9204bc6170b6216bc03a898b16c2053ca63867e801b190c31d80971e620032349c74f0fb9003670185dd001a1d3c84b400d9c0617742ed8075001a025c34987c91cb254dc6638f0d075e1a1a786c6450f920ecc3d382a3087e1a4272cc0871e91380e04b86930b5e3da4a0e87c90e9e1a4c04b80750b5e3da4aaa8e030fb93866322864700fd380e2d78f6900ea1f34b1a80871e9236c63918c39a59238a45838af514ba4a6453b478b8bba425a006c63b00190a662d78089010a23849a2400d812e1a4c03a82990f9a00343c5878301c650742dc92070bb630e464a8687198e005c1c38254998f47dc06a962c992b021c7864c39a61a584ca43429980ea502414c4373961e2c248698af6864b50743e44299812e16bc7b48693283a0dca04bc63b064a1f343a780750c3a186c2f98693012e482414c85b9240e095c61c4299864a187430d874f012e482403a8645087e1a4414c82172472102c84c84bb0f19025e19287cd00ea186c30e86470be61a4c04b85b9240e095c61c893b26ca4b0261cc281119a1e544ca89dd143a2ae456d8af5162636dc49f894311da2cc466386330c62266c0df8e58919b24ac4998bd1166256b46db8e451332278456e86330c62266c0df84fb1cb1025e19287cd0c3618743498075012e24ec0088c392aaa43fa04bc8cd012e426407140978c8e233404080750d26025c8e148cd80ea0c943e6861d0d26006461c9555119a510261cc0e325563f0c0a948cd80ea5554714432580ea17cc31d832508b716e42ee845a864b0c9403a8c39119a1f7261cc61d0c3636c2466c0750d26416c2c5861b0c8a10fc19286470ec2020434880cf042e325402692b5028e3e7a358c31114990c9603a85f3064a16e42ee863b08b74d843588ab9161a116c58946b18f2a24ac5e8879d161e301c55d432580ea186c30e86470d6224ec9b283248f131b6470146b18c8e1a4c03a86450c763aac8e1809701011a4e321807518721ac43a78693119a262c982800d0f9a0eb47fe85b9240e176c32286470f1216ac76f91eb049f386412751eb81aa0e2a70cc79512562f4470c92f7259a4dc270cc7a115220c3c53c47898d021e2434985b709e605441a4834d200e450477a8fa5246e1b8470c4ffd8f06038c2d78b612aaa531c3238ffd23d5233661c86b10d2601d430d861d0c8e23342dc85dd0c8a447c49d92c18022401c8a088d71a06226a88fc3ab2a29233630e861b0c8e30e435880750c8a447c49d8325802230c475583252aaa233288fc7cd00ea02043c1815121ee038c5ba84992aaa386a33fc7dd0c8e19fc76f87c909724b02358c63b0d6138765ed87af223e483a358cc3900ea1ac261cce1d0c7630e4798c645287130e670e861b0c3a3a6432386450c7630e487b80811b61387670e898b260a3cc43a787c9075a19149a3525996c249629a3d2090c8e4d1a966c89b2599093e5838af516262974917889b049e24fa9a3c08302a216dc273821984321a42798c63b1e614c164c582f1248e0ea43af95cd08113cc670e898b00ea425c2ee85b10b5e2d84aaa814f298e3cc492cc64729953cc63239209200e3cc47814e1d80ea186c30e8e1d0e9e48243e287e52a5248e2924c50d0f1948e6aaa9492a45f2c1c57a86e116251f9690385db0b52090415c850d0fca0d4a70ed0971c3a3d6284bc0750fb9387603a858b0fba177430d861d0c8e15240678e1c938f2bd4558911514a9093e4768655163207c453b4075849e24f403a424f80ea093c30b8b8b1f5610f421d89c70c86322e2368499097e01848af49c780ea185c7d5843b087a15cc3238c8b0ed2271a127c0750c86093a645c64300e930e62ed90e68a7b42c418990a6871730a41bb826f06a9093e03a863b049e01d43e7838b1916160429c853d255604ac61c87cf0c8e1f2c9b09543129244ec89593e09873093c03a87cf191614e42c0864718724f32645c7990f96322a61cc0750c8e3da429c90f7193230e2822ca7f1eef0c4c5184f498f923c360d48e158c8a12fa6a3c7751a0a3d223d3c75f2795093e03a863b049e1e9a61cc61d0c36429c1938c30849f0e2c2c0824f12c618740268fcd21b91e9e1c5897a849f0e2c03a858122ee3dec7ac854126c201342dc8d4722a21f24391824f27a61e9c4768c3912222f4483794009a8f05ec86e438b80ea190c1c54669875e51321c5c0750c7601d41c586691a8e3da489a8e150a724aac2d790671ddf1f141804e159ef61e6477f8c8a9a8f01d41c586691a8e186c30e87c52a520c126a3c0750c8e48bc3e587cf0e320af46a3908912ae3ddc7aa4d47870e09547b2438b80ea160479a838a84ab09549ca4c39a1a21dd43bb8c3927ca)) (q (ReplayFast.packedGroup 6 0x1a5c27d8b859a06176c90385df0b7236dc3d081fb0c8218fc1ac8d41170913ee0068697240e17743d38c3904ae2c0455d8b0915ba2a9c4f08a21133216e43ca892b126224cc5e88b6b166230bc4cd873b0e7220348fb95e703824fb431c835f09f6327a61cc6970bba1e9c2dc953d21052df686582e88cbb05443b4865d0b6e137c3c6826d04ee0f1a3d3c6970bb6481c3d38b7d07522c648658fc513a52f9e57d889b15dd2df60e288cd1632432cac9834e919b0bc49238fb50eae1d540a784088f4f01d4a048697838a00342d785b1191e233434b87a7216615bc2ba80b5034e45547d3925b2996491c9a286411ed11e9e3d381c50b5e2df489a8f691c52199c1754b7d8f4e0714a0e80750d2e1f34aaa800d0f4e3c340e285af08f616c49a285491c8e2c6493b87c904061c8c5be8be70f291e9e0e285af0f4e231e7b4864127991e9e0e285af119a16c40a794c702922d8400680750d2e08943d3871b0ce21a9cb2b830316391e9e03a86970f9a55540e285af119a16c40a794c716c200343d387d3a48e2c623d3c7230eaa4be40099007228223ccab088d68d2f233400681c50b5e323c2d880750d2e42cc2b78575016a069c8aa8fa7299613ac3ee92470c823da4b1a469780ea1f7403a81c50b6204ac2d7800d0fa61e9c7869475096a1f241c786632b6a1a5a3d3cf690f4d1f4e0e28075119a16c42d7800d16c205240a78b790fa60d241d487af0cc62f6caaa879525c624c46d18b6b18724b2433f8725118d1f4ea63834f24421224894925f266a004c3e94b7986962de43d748cd919a07142d7808911c202149a28db58eae0eac3e44db185724922466c0750fba02240e285af11c202142d880751fde4d1405983ab0e4243546c983ab1b621f22463cab315f62bf457786d922651a163ca8931113a58844998b311b4624ac5ff898913a22acc57d8afd15de140436c8c071e2e1e243bd86372afe1ca4337c1bb144d071630d866f0bb6143490385b9038a1f3403a800d0c2e187411288c71dea2ae456d8b1315fe1d5c15c8685083e1e3455283610f8a1b5c13987a3055236d449f48c7838a003403a82250c3619bc2ed850d240e095c2ef85b90f9a185c2f988c705021d5c15c86850f1a1c6c4668794918f187430d86170be64d94894925f00224cd40099141083e235c00f803100761e54494893317f22cec5988d4f0e721cec3f2c99b10191a1630d875707561f92337c685038a1f3430e861b0c2e17cc0068075044a19bc77a8b13154a0a041b088c71c064aac1ff84070a1a3cc438d814723fd231e56d8ab9039655541f1944e8cdf07140068075044a1a143e686171cb23c3489a92ab080e15142c5861d0c3619bc009915502fe067c08f466f8c36143479886d70e3619bc463817705d9231e46390829e631d5c3c682b900ca051c6c94f0daaaa15242a0858b019e18fc3208ff09cb31a140e287cd00ea185c2f9800d1e1a0f8c89a92ab025639647a48f3115de2b4c5588af1153a107c1b08795125624a45e888670aa22cec7fb8c890d6e1e3c1a14f4995ee3cc666e876c9e1b555472cd6152105231eb0487948d0b07143e6861d0c36185c2f9800d00ea163c3428ef505020eac463861d00ea186c3428ef50c2e19047018e9907fe43dc0404e038a9215042c580cf2401231e5898b0715b62ae457a922f03962ae457f8adb083e28744ca955504ca0f8c46088f322fa3d442ad86790e72150e073820316da0c1c54741cb95fe2bd4917841f160e2c4c50e89dd132a29dca018b2f289e24fc49c83e711da313c699831d167605a4644855b0cf21ce40e585210a851a1630e861b0d0a3a6487b88c707fe19040408c4b862a1022463c3e3038a00343e686170c3a186c2f9858f192a0f6c1d5945b0f2a24c444e9621125215445b5892b17fe312c46382650cfe5112654c61b029206042da8b7526ca1262463cb0113322b7455d8b091522107c6df8c2f1ea2578c33c46858c2e01d4aaa85410b1649fc50d8b188cff2bec56b8ab52922296222dc01304923c8c1a741c580ea185c006845b0b7217740e28b6728c61e520e2c45b0b52481c30d81c51e4652da0e2c00d0c2e186c0e2845b0c7e177430e88c7223e004222dd09708b6071403a8617001a416c2c58e0307c619fc55c8adb160e2c346548afe8cff01d430b81c508b6416c2c58e032556101c1ff83e3001a1a1432095b50cfe051c5ed46858c2e00343424e1d864229d2701d5550a92519c06c80cf17b618fc32087af1a423b7a463c8d7003a248446888c7267a245a5b3cb07161a2c4c36d824e88b7425c0e285110c2e003403a87c50c82116c1f18e9907fe43dc33fc8d7003a24844688ca9118d116e2a485410b1603640678bdb1c3a483c04085ad078907162f9807508b6071430e8617001a01d45b383e3255619fc65bcd25210e4e5c4d34b678c2e003403a87a7aaaa2d9c342c79512622dac1909338838b01d42f9845b00ea00343428c950f4e0f6c326824903c2439c031861b0f820714ab647a7801a01d434286170a82162c93f83010f4e2d9a64ac61d0c364d94009864c96cf2c1c5868af50db2093a3d3d55516311a1630e861b0c2e3e4c1d58f23127644a492f80110fa64cd233fd361049e1e54495893117fe2dac962865315de2bcc5588d2f15e1093e55c8adb160e2c346b68afe812f) (ReplayFast.packedGroup 6 0x481c2ed8e0f0c9614343c6827704ea19246a0807e8a23025c0e28511016a1d2404d86970bbe481c707865d04e3192c04484930eb2020c36a80d5210209c204bc0b5038a1d2404d87c9016a071403a85110c7a147c04d87cd1fa6068c0d481ad0b6216e4325804d211a025c067811e8a3f147c05a81c50a221e544958bd10cba50fc59b465d838a1e544958bd10a22003403a8225016a026c3e686970b72192c9f180b50e92026c32e87c88d2f27cca1c93448cbb3f4c14d9439283a177c2ed8e0f2491162e0d487c88a3f07143e690828a23003403a8225016a026c3a48801077e018c381850d0f1a09dc13a87c905ce4412225cd3914b50efe32592e0838b0efc84b809b016a17748bf81c4877f02d404d8801212e072e2ee870925fd07162ee963513e618f4a1c409b80ea02d430d81c50e920034112809b12764b4c55287cd16260efc30b94412aaa0f8c0e586490c7a099e7b4840b0daa12ec13341cb8dae1bf49b38af516be194a04dc00d0c2e186c04d83e30c3a17cc288865d0f2a24c4225889d00224cd4750801322aa497cb10801f039642c427dc7c5060d112e22580b50c2e186c03a800d038a38a42888749044a0efc32588d101aa15142c5851f2a7d112e03a86170be624c444e892b17a22ffc05a861b0c3a00340e287cd01360f8c714865d0d2e14443a48225077e13ec38786d70c96020406a92170be6107c6df844b01ce13d405b878d0b5a56c2387cff70ca618f454e46979332288455d8add2282107c6df81cb0f2a039c5488931075e2dac127465d801a565a28fc3af01f60c02288c649016913ee30e861b0c2e17cc65c8b77279e4d9499a912924be00ec00f81cb0811026e05a861b038a1d240068075044a0efc30b861d2aaa026a1dfc5df240e176c2d38e0f0a1a0ab636a826d0f19026e324864b21fe026c0404267852e1e320e2c0750c2e00342f980b5038a26544ee8a1d157224ec57f8adb161a0a0420f8501055a112c1f182670fb90ab6280841f112e22745c785511676237c6448f510ab61cbc31b8521031a070433c8b6d0bd5099e7f78f590c92162c067960a838b01d43ee85dd0f36144403a8617001a187430d85f3016a1acc29387b10b1e1f1407082ad2aaa0f8c31e8f69077e519c3ca892b17fe07145588cdd123907163ca8931113a58844998b3112562ffc0e2897d138a497c56c8ad31a6e0a042808653123a55fc225863704ce10745a741c58f2a24c444e9621173236fc0e580e7060207121dfc9d114222acc56a8afd22520a042808c070f2a24c44998da3113a2cc42258f170c6e106c0dd87ef11aa24342ec8747188d0ab600685f30c2e1f14156832114cd0ab6ac58b19055a0c8453542ad8f2a24c45b5841f1b7e039c127c67904060c1a0e5c795125215444988b6b113a107c6df8f511912112c59d80ad01e6134459541c59eb62a32070c7c10f8a177495d88e90e0e1b542da834b0f5d02d6070807509f6093c58981c5001a072cb198107154a1f742ba8361148202d42dc92070a7214ec99682ad06eb07ec3878670855b2c1c5898af50f4224fc476933a85330c4c54740b580ea0034b198575148216bc2d88c8f0ade069c05a92c3210e0ba499641cb81c201d427d824f1626003458381c5212e08940e585b9240e176c466865d15ea469444d893f11da439c0b492a303ca0aac29d8c28839700342d785b116c242cc647814f0aea15bc7d3925b248d0386006807509f6093c5b38225055a03840e585df240e095c14c871b03f619c489a82ea853316e416a8b13154a0d8455c8aff15b6107c5838a1d13ba2bd491787a726ce513c5478b6b07c647dc66383be8397071400680750b5e16c4aaa82991ed2238404394790c820ecca9d93a481c301d427d82ad154a00341278b670ede2b6c5838b1315fe2ae450e89dd132a07142c78a770586072c2dc92072826038412b893f1272250c4a2851f0a4234cc4398b310ff2266c20f8c2f0cf21c8c39d87391cfa1f2403b8807071e218c41882b72bad072e03a84fb055a2a941278b13001a2b6c5838ab9038a16bc2d8812b108217442e981cb1c0644d44708545010e162c1ba81c322be4d4a1bac075001a13ec55c824f15b60ab455281c50b6204ac5898b07108217442e981cb1c0616bc0a38696839729dc5898b07143a27744ca8af5245e4f1c1ba839310063be40e54841954a29dc1618361143a27744ca941301c224e44a1851f0a4221cc5988ff3277a266c11c823b0fc63be459384f70c610ab627d8075001a093c5b38adb16262bfc5838ab9143a27740e282ad0b72481c12b88cd151e4f6c16a87a715ea551490047a7883e226c49f894311da34cc5988169185e19e44cd873b0e72469c4208b26855b13ec03a800d049e2d9c0e285af0b62053c463955514ee36d477a8755248e4dca127c4fb038a003403a85dd0f9a16c42d78c8f049e42cc2b785751f4e069c05a82ad2c6a3da434bc64127490ab62ee85af0b6205245bc924707524354a3a8e471fdd093e55c8aff161a2c1c39285010bba28744ee8adb049e107c69786df0dba30f447c8d3317422cc4489844b205e40c41f182ad004255547f786372026391c3008115185513ee27d800d038a1e9cb1985750d2e30e42ee8b8527d5197667c86410cba18fc14748cd875223323bec77d1b9d13ee61c81c50f4e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c3c68fcd1306119c848803086eb186c30e800d08020fe40408025226a4aac84382e8842716a430e861b003e003403a908904264d947508013008205fc5d2822508e6142c032837519291a5e0fd867086370c6c85842138b5200345d98617130e01d41df803193a600c20c3c3af04260aa2070c3af04260c1a00fc00d01c210042d48697003e1bf484b80170bba51f40c3469781c216a400f800d07f2100434b90968dfb16a400680e10802007c03a861d0dfa061c3ee427d84fa09ec6a0418781aa00342ee95b50016483404c818716711bf630e861b0b520034070840107f210141f1801f00ea1a5c636801f001a03841fc960a8d2f1774ada864b20e916a603a953685df0164177451198de19e21e8c57f23e103863c580e08533021c249916481c3038400f800d166e27cc2d882992bc242249d683d104e24dfc9a2427180ea053c1388ef487a3021465c8152853300341e880e1a12e185c00f800d00ea17747ac8fef0afe0384a3386430c7a1442124c313148100c614c8a40803f007c01885a900ea003420284010fba44d42ee8248803f425c2d48031003e17742d896350b1617749d68e192c6916a603a87dd00ea00c471485a9226a00342ee86968b5b139c1ee84be8b531e2c2d4458baaba162a2d4c00d003e0f462d8807507a21f7212fc061091a01fc0a9403184be00c400684052112425c2ee8bdb21f514f61d5955284bf097c84b445b8e4240b212fc01f006217741bd90fb0b5e445c13d82e68063007c03a80310fba01d453b800d0bba16c41e885af28ea06f6923938683730eb40a78fb480631e2c00f85af001a2d842d88149212651d43e9401f801a01d42f9801f080a097c5838b0d00622ecc52081b90b72481c2ee81fb16261b6c9008d4106b2070477987a2837300342028075275a4802018c07504be2c1c0188aa512760a0458689dd132a007c2f9800d14ee0b0c0de85b9240e177412b8b13250a0d8c49f886b1a66116c5208f4103723d8222dc4050afe18ec2a38aff01721c941718677044229720dec075160e2c3400684050c361524a33847b08b6006424c81bd0c762c4c9428aff0db6250448189aa88b700342028ee30afe186c806403180ea097c49d800d003e1014018845b275a364a018c07504be24ec1d5951500ea097c53b800d003e00c4771445b8b52176c903800d071647ac1bb8b750a76116a12fc0752812097a22dc61d0c364d940098f8a84bf007c12f8e2884e3429c18d840884bf185c0068ee30afe10149d689870c3a186c3e286410c7e364c01f83070a7906f638a8270803f01d400f8b0d15ea06f41f186fd037a3a64006840107f20f8c12f8075003e2c1c22d91350fba0926ada865d0e3906f612f8075003e24ec1408af5161a2c1c4ee89950be600345d98a41049216e490385dd04ae2c4c44d8943166218c431981b9837a06e479e424984be00345d9801f00ea185c9d6854924060924a338511a29a1442124c075160e2c3457f87250c2e00345d993ad130e29048448af50db224ec50e858f07561c3c589871904ca24443ba84f504920d5c1a785ad098e432a124c2410492019475e89088e1f01d449d83ab21aa0a7418382988d5323fc35e425f80ea007c57a8b0d04be0f8c35486fd8b72177403c8b128d5301d400f8b0704be0f8c00683f908023a6422d8075226a003434bd0f5265d116e57a861d0c3643dc484845b06b24884a9a8b128a3f0ebc183425f803e425c03a8a77001a3d64018c57f063e2902012d0cb08b5007e3c5861d0c36185c2f9800d088e149c012825f26ca0044009925f2396401c00e88d7003e00c436c8795125624a44998bff11fe1544598865307c63d1425683f5110a223c2a4946708f61b0c35d89ab04761ca43ef842b0aa5097e006807504be147c9d680d508024aac0a380650fba1976ada800b05dd147e03a87dd004a1874006851f07f24aac0408647196d147e006825f0f8a57840128617130e1524a33851f060e084c1f0803e8a3f57844e9451183960f744dd44ad895a129c3184277954e576453c425f804a003412f920d04ee4aac30b906713a60efe1d7830084ef01d400c861b0a92519c24c84b90fba09c669087ae84bf009430e825f07c64aac4d390871b821ebc9ad425f801a01d42a49093030237043d787dc83971aa40e2c04908e5025e03084012125009630e861b001a025c9b280110026401c204801d11ae1b644f5879512562ffc4c980252bc20c6c853402587c62ffc30e861b002600449b288d7007600342238f030eca00948a08fef21260184654409b8c8a191c040409780ea1f7404d83ab001a43ec3d7922106fa0dfc200955b012e3fbc00b920d185a25640e2409b8756185c00687191b82026caf090d517d6419c0e2c29d060e274a05ac725169a1ddc12f91a681370eac30e861b001a025c04d8499244243dc22d80808137100425c83d10b69025e00c83f92ab60f445b8400d816a18f403a8097016a026c0e2874903960034083827104ee5102138c075012e02d404d81c50f9a2c4c3a481cb154a003408383bf0b72177c90385db1c1e144424982710daa29dc115802b071e2fc2288cdb11de90efe05a809b0d2e072e04b809b016a01d44008cb9077e072c286c9731de9025e04d80b5001a01d40e28749044a025c13b863d0a2109de043917f0bbe) (ReplayFast.packedGroup 6 0x15442f9827115922b6475280e70cd209f618a8a8c84e354dc12186170be61e544998b311c8a09c413e90a30c760ae2177c31515050ae64e2879512562ffc56992c513d633141f58a510136027c836427daa6e090c13887950be624cc5988e450c7609f2156c50108363364337863684fb1e5449485511d4a039c28a8f6b12562edc5f48933166224c46d18bff214609f4a32879512562ffc4f58caf198a21d41f582d1059241b43348a4884fb0a0454e96310db232bc66283eb149641b45d181ef01de3cf2138c00d0be6185c3ca8933166239142c78abf152e09c431d8ac284eb0c545404271938225e43ca8933166224a42a889311b4624ac5e88bff0ce61b646578ff7095a3d1413883f5110a09f418a8275075e2a0213ec88f1252154449588ff0aae156c3ef842b04761ca426986c084eb039c18a944d150109c66038f1719b2176415988d284870eac3ee8beb02a2026a0dcc7250a2a36ac2128427143a265446088f31d4a150c5a6419f9b264a94183415389f21ca47378a56824338743ca893316623914494855112622dac6d1892b17fe0c845348a73136225a484e92dd14e229bc5358ee90cee3a7416f8b3b2146109c75282b3144e3ee464f80ef169502661f5906c80eb2adc74291968063431c5644025a966297200fcabf15922aac6978ac4801b007c01287490c96192401885a9001a01fca3680d5016e06b43e4400d801a007c012874900ea084c09092070bbe383c0a9809927cd054e284849305590486012803122fe026459b800d02425784853807506563bd2090c025166e0264018917f1e0601d41908ef4813300c403a800d003e084c01287490f9a021465c96070132177c9038e0f0c92332c12182b90c9618f42d5878d010204849aa80d5016e47dc08841218ae2159c2b484552acd0266018801f004a1d2465c8085001a3dc44f985b125864d142a2819f028e582a018c61d0c3601d40068031013224ec8aa801302fe0cac85380db0afe05ec0904099804a007c0a98031001a578430b8025003e3dc43a487c50c96026420283f9010203542a2819f028e02dc72489be833f383c03282b908c50266325901e8063009400f80990062054e90385a71995026603a9458806301d4a20861d001a007c012803107f209c404c87cd02a60e1c0cf82750372582a13ac00d003e009401883f904e21f340a98387080a0f8c7b887491c1e01943258463048602042a2827f016207941df876d12ed09c6906960a833f3dc415c864b00ca020484780990371054e006803107f2187430d8075003e00943e692d319722ddc237830f081100c630e861b00ea007c0128031240e169c6658152806301d430e861b0062054e87f893a8063007c3e68031070e00340128f7102a6067c70780650c96090c13f863d040106e60a38f04833f0094018854928ce034c24a960a82a70ae4325864900ca020406985488063187430d8075004a4b4c65c8c4a804b16a40128075001a007c10982710bbe481c2ed8153080a0fe429f8b7d00620bbcb1f819f0e9e51d43aa864d08da4d449ba419f803e0034b0387c90f1a4fa42848fe6806301d401880250b5209c42ed81530a7e2df400f8539037251d43ab87550b6e11b40cf895c837300942d482710bb6054c29f8b7d279600942d482710bb600340a9853f16fa01d400f821303724fa43e441b987f2322c29f85db240e177c0e18fe721220bbc15c84670f19054e13892070bbe16a403a800d003e084c0a9871b0d2d054e0dc800d0b522ecc13885db0bbe009403a801f042609d40a9874f0eae1d547f38781038a09f443f41538bb6177c00f800d2c0e1f241d88fe702a60354b0f41538bbe14245d9916502a616b40e2427580ea00342d48bb3006106e600685a9176609c42ed920700ea007c10990cb037214f418d8755219614f418d850907a230a417782750f190f4629d8375809211e218dc409062a3bd2138c5a9004a00342d785b104e210144708087063644d41ba8d25274a421c0ee82ec86eb44d40068405064b191c4a4431b8b520034012827108024f34980943284e316a400695e1004a16c42d78075003e4eb47a5906706361d3c3ab875504e2507419286410c7e097c76f432580620c1c1f081e10c990c6e0128325004a16a400695e10b5e01d400f82130636142427381c48637491c2d8814f001a578403a87c90756429c18d8ef485770aec3c6427d8ae244da139c5ad0b6d08fe1288e16830f0eb43e4402580ea003400f8213004a186c30e8011030e1d5c74c85a904fa08fc139803084fb100495590f7230e051c03282b904fa118a139c0250b52007c3e6800d0c36187400895e1223e47da11fc01f240e0ae400684050eae0ebc69282170d220aa422a82730f19084e34d8224830f009400f800d04261a840c393ad01aa481c1778696830f01d400680250426007c350861b0c3a00443ab85f30f9a061c2dc85df240e447c38d82b90f1a13d4714823e830f007c00686a10032005c0c3854901a6519c38d84990ce2018c0fe423f94ee2a947a08b128427186c30e80250022003403a83d10062493c69241878032007c3e6815121ee0eac1a88e1b0931009630e861b003e1f34006807504260f8c20293f5001a084c20083f90b52187430d8617003e01d43ab8081004a44d41ba85df240e0ae411f82ef030e)) (q (ReplayFast.packedGroup 6 0x7c3e681730c2e0a042f9819f013226544ee8adb15fe2ae458985cd081a23046278bd111ba1e844cd836f20d50266006801f0f9a185c14085f3013225f44e28aad29c22b743ca892b12662f4459887a10c660dbc0dd906a8133067c1d5800d003e1f3430b81730c3a17cc28a8465013230b46c9409987560a74889809913a511963ca892b12522f442a8846922f23354b0c419f8756003400f87cd0c2e05cc2f9858f1596280455f8ac7158a2aac5668dbf0f2a039c495826515860c540cf8a8084271f3400f41738c76003430b801f0be654dc3e681730426191c64c83d108ce0b542328adb1626501c5524465a49e119223cc92b12522f442a88f2f06591196232879511f624a2233cacb062a493c54043d18eae0eac0a88c2d06a20a5c865850b0f1a016425c90f682e7007c3e6800d0c2e17cc0b983d115ea2bdc232c79517a658421e8c3d102fa1e54495892917a2154419696111d4a039c33488fa87a32b2c121c329149d05ce0b98217222505f655c8b13245e0fc46698b0682e705cc8f78af482e7003430b801f0f9a05cc0be8ab525fa0fc4232417d803e1f3430b800d02fa2b6c3ca8bd3274105f6006801f07561f340b9817d15722c4c1f8915319a905f628a85f30f2a24ac4948bd10aa23a94073809b02a202dc1a880b906b2306c1f8925682e709d45654153952a45ac68a4099809a161486e81c302e605f41a8401f803e054c00685130086185c2f9809915924c8c56c8af31546090c9278937151a23dc51f4243956e0fc49278a8d0592411c3e594de8133007c04c800d0086296492796428133007c00680430c2e144c04c924f04860ae649b897a8487493c15c83d115a62ab41218a5088ab3ebc66c43d1a7ee1b641e88a7f14924304280902687a30b241e886b085730ae454a43d18a2a1b64b4442b9953a292c121c50120bd0266006801f0a26010c30b85f3158e2a5c04c8153801a33aa04cd24f15861b645408099155624dc785409985922afc56189c1140214045278ba3122624646278b311ea23c5c476883b0caa194c29084ad20d9007e04c8617001a007c09983ab2a6e054c22a920082a717cc57f800d0c2e2b6c5658b0d160e04cc1d581b917a22ffc57a86d919aa19541e88b12803f185c04c801f15aa2b5c56c96270f2a24c45b58b4d04061f1417f879512622dac949401faa6e007c327809905aa003414085f302a62b1c3ca89d5142a2bec28a89291266154459885571e5e322485180e7084e109412182b882a7007c3278617013254dc16a800d050217cc0a98ac9143227649918afd0f2a24c4494893316d615445988b9f0aae3cbc64490a301ce109412183bf1519090e3ca8933166224a42a88d1901e603c4593881b110e031c60d84ad07ed054e2f9824302a6106e28a8795125215442ab80e7077d054e30b8099048614542f98795125215442ab893316623914797892b176e2fa44988b6b1b46007c327953705aa0a0420d844702a62a24851846f14fa0eac233446f884a1c9428a8795125215447b5892b176e2fa44988da310ea0b441678b4b1f76206444280eb018e397c60d4467a15e11560a88beb0fb9054e3ca89290aa23cbc28a855712562edc5f4893116d61154223879512662cc44988da305aa428c0a985150f2a24a42a8855701e203cc68c8f6b1e5e2c9c408881b1126031c2158f451835106e28a8f6b1e5e155c97180f3083611565cf92f31699106e8518ab31d1e106c15686df1d0d090e04c800d158a07ae3ca893116d62d341018315249a2a0200fc617013200342f98795125624c44998bff1b462dac5988e45003e2b544be8abf15ae2b64b138ad3258a4cfc8518d530f123a7436c83eb09f21ddc21482b324e1007e00685f301321e544998b311c8a24a42a8893116d624ac5db953705aa0a04121851517d23cbc7528f6b01ce007c5828afb15e2428c5cf8e3503d60ae61df8a8a83d7109407980f11d5e3eec377808d83d6342200fc099001a185c3ca89290aa217cca9b82d504863a94073892b176e2fa428a8281003e111c4998b311c8a24c45b58bd117fe0ae457e8af319aa2e7c6628b0f011a115455183bf19f9115657990fb0dae34241e8c1e528450ae604c800d0f2a24a42a885f32a6e0b541218ea501ce3cbc4958bb717d214544998b311c8a24c45b582b915de2e7c2128b4d16da080c28f8a86857302640068795125215442f9953705aa090c75280e712562edc5f4851512662cc4722893116d62ffc2c78cc50db227ac65781e507d60ae41df831b9ed623fc138887505a20b241678009151222a45cb89aa84e32a7c1388a7c857354dca1187dc84e32e7ca1542438f2a24c45b58da312562ffc5638ac9158a2b0c36c89eb195e1c945a6852d1a0a1ddc7dc888d0566211a00fc79512662cc472289290aa224c45b58da312562ffcb0c868508d2308400f85151e5e3a948518cc5173e4b5c21286d90e4a2d3468287771f722db41598848813318ec00682710c2e54dc1218aa5160e2c3457a86d915962b6c28a8a1d13ba17cc15c8a8f0cd2026c0738a5d013e155c4608c4f17fe237466286550ca6428c04c42b98a2a28744ee82c90f2221945a1883d1662239c25683eb1d4a428c32a80f120da2972138c00d0c2e17cc3ca89290aa209c45638ad71d4a039c33494bc84e3003430b87951252) (ReplayFast.packedGroup 6 0x21400f80b5024209f41d79607227246ec8b288e1229a11ec39182ef020e0034495893116d60c6c33a841308372ea42b38103038a163218dc8ff21a6364c577427d84fa52f418d831523b90c6e05a812105de24c45b5801f01120c6ca618d5308262ea4a4086a6863724c45b5892b11fe007c04294c30e4a354c2098c7108f6434c9fb42ef824202d4044801f001a42d41c783af0c8a322c25f8ba9082610dc31d827d04ea1e54498889d1ff61e544958bff1262368c18d90c105de0f468188a5486370c5453f42ef92562ffc15088670256430454382c9068a1adc4e342a1952a430454e41218052007c56b8ad905422b543ca893116d62d34101924d15ae1e544988b6b02410a8685a83af05dd02d600f83ab016a0a843ee42718eae1f72090d62725250176559903114ad010621891e680530a0400f800d0b1e1534014804102422bfc0998cb9075602d402e40f396262c1c28a85cd143a27744ca8af5245e33548b8893f059a0b2c627840300ee20447dd912480bb2c4c5838acb143a27742a68b0d01e601746de86db0bfa18044a087ef120622a479989aa83331d5c0cc4121803e09c4006802902421d5cb0380a684e3007c1d580b5024300a43ee40b58eae1f2203bc601200501060068029003e42d44c583af0c76190c58e8acb154a2c4c547922f0a2a17348bd40298f9a1534014800d003e07ac09980770c7a01045518795010a0224006812112550106006854d005201040f5813300ee193c00f8281016a09c4a9985150f2a24a42a88f6b12562edc5f48933166224c45b58da30e4a1c7c1908d53173e0b7c7ba83d10aae428c2374271801a153401480410a2a04cc3ca89290aa23dac4958bb717d224c45b58da30c9e0a044fc86af1542111c3928b4d173e0b7c10183d10aae039c28f8270816b02140448315016a2a2203bc00d0a9a00a40f5801f026601dc13bc75d0333581c58e4077801a153401481eb02661e5449580850112007c03b8aa3024302d467e4077805200342a681eb02660214044801f00ee52f405ad6072272493203bc0410a2a00342a6802903d604cc3ca893116d624a42a8858f003e06645cf8f6b12562edc5f48da317fe0a043928b4d1eea048416a831b0c0201dc3f78845109a22a413b8a9d2c621b647dc8329016a084218dc7951262368c3928f7516d6354c212892b176e2fa4494855117fe14542ab841b062a46145438653198a0c6a090c54d0f2a24c46d187251eea2dac28a89290aa22e7c7b5892b176e2fa414081210c021fbc59388a904ee2a746fb8a64833314543ca89290aa23dac49588ff17fe0a045088afb153e2bbc65786d910ea0b24544960708361c8c0cc41eb803e0a84a20837b03d50f4630087ef164e223472f8bad0c5a526474943bf9e2a19ea150c3ab010a02241df9139054243548898b18877f0eac00f87c884ef1c943ca892b126223fc5b58d5305be153c652887504763bda132d14d254107ae22d853d16a50106014800d158a2b2c00f87cd159209d4b03875d03d62b1a014c01f216a00a41d78b1c80530ebca43401f801a17cc30b861b0c3a007c295936524be004400980290a2a01041328043123e190c00e88d70c76401c1df914108461fc4881805b12864cd41f18b310d3a09da1dfc7cb04c909de73d847284cb007c49d861b0c3a09948aa8ea109f5099630e861b03730c54858419f806a17aa053c3190f2a24ac5e8831515224c745f0401f803e003430b819f0c7a06e41d78cb90266029c1908e4914d5029e00f800d0c2e067c0538cb902661e54494855103720ebc2f98e4d1d49084e024913e8373003430b801f19722c7409940a7803e32e430b800d033e04cc13a83af0c7a3924053419f8c86007a0b9c00d048503ce5838b1315962b6c5868dbd17a206e2046c3eb20da05a200fc01f0f9e007c30b800d02e6023409980f30f9a0d0a079c1730c2e003404681330be6084c1218795125624a4499847917a215445988e111d4a39142138bb717d200e45e8828101e617340c887a1095a1734851899b21bd03ce07383bf11f50266495892917a2468413b408d8132111c30b8173003e0894006876f050217cc3e6808d13ba28745838adb15fe2b2c58985cd0a2a03cc53b83d115ea335449f89431a2e313c5988e351e5e18c44cd8427167903ce2e68aff15b628744ee8995190a24fc4a18c4f1d462cc40cf8f2e811b007c3e683ab013205cc11286170b1e02345028ad715ba0c8453583d108ca2b4a046c00d003e1f3404c844702e608943b785f30b1e38a41e887950756119c28a8281125624a44998bff176e2f442a88b3117d23cbc7528f6b1c8a0234079842704ca2bc497e90a32b323f24ae742659c8a2f445db826525ce2dec0c887a1133612b41b78b5681e753745f3408d81ce0a045848b0115ee428c662808d06022a42046c42701e203cc5938fbb10061b94046446794022b1c5668ac308cb1e54132892a87a30f446c9419f884a109c16382c51f762d2c4cd81bb1156172c86d409982e6003430b801f0f9a0264099819f0687340c196419f8b1e00342f9861702e6007c3e680990266067c28a8795125624a45e8855107f63224708419f92f2280455f8ac7158a2a5c5558acd06c236fc20f8795125624a45fc8bd110ce154459d8d670f3e523435b86e90f1e0d0c7c78d4e8133))) (q (q (ReplayFast.packedGroup 6 0xec6e7801f0f9a1d9c099828f19161a245d4428f805200ec6e7801f0f9a1d9c0dc843b013106e60089194814f5684123837d078e19240538dd5051d04ce01d8029003e1da42829194814f0eb47918015051d02665e1810113a500ee00680990076029c3218132814f00ec04c801f0372029c01587dd060b124c3ad800d05322cdc2db9163028e383c8e340a7803e00a404c80a7001a06e401d81731fa64d441d891410a5600442e68d031a15029e006803b0372029a177c2c9200106e604c803b0372007c0148e29037b1d6c249808705de2cdc2db86d50f5a4b0c84082ec8373485c04c803b163a06e43e18099003e2c7401d81b90c9206f40148304837b1b34a6641b9803e00a432181070f9a00343e48fd308ce4d441d88445002244a43ca8931113a459431e80110a5605fc45882651c764cd201dc0990052007c01d80e508be14320c3c151288d03961088ef501ca0eb40de818680770264014801f007606e410fc2f1075200ac10f84088373026400f81b9092616dc1a1c151102506e61a183ad03710d0e01d801f013205ce81587c880770264014801f02e6084401d925f075a0d0a108c75b04210d0e01587c924be03940dec14f0ec601fc3678c2c82e70bc41d4802b24664aec2048b53091e053c2d9403b81320d0c3ad872302e600a43218795125624c44948b6b0aa206f41d6803b225106f600f80290c8611940de803b85be2edc5f485152162004400a801308b601dc01d903f0ced11960de91288687007c0c38099042206e601481b88423124c59a95a10f52091c36a41738052007c00681730eb6276c29581bd81ca053c3b1807f202e36e20b9c01f005200340c387c90a56124c59a85b70f522d1a079ca8b05922a8204cc211003e003404c81bd026603cc54792470fba1d5428440f3801a06f404c8acb003e084456d817311822bfc22d8133162617342c7834314ee03cc0068465240103ce5838b130a2a17344ee899515ea03cc66a873b127e250468b840312061fd44528f3316fd14260148ef51386053c1d681e306ad0d0e64282c11d4624fa0dec00d0422026456d8b13159617340de8343154a2f8449f8d1719ce02e431d83248687007c108827701320ea4a4341bd803e084413b838f001a026456d8acb16261734014817311b6266c5838515143a27744ca8a77190a24fc49c8d1710e6497476b81bd154a4e1c1d893bf1dea08e411d823309923b0a13bc6930f9106f604c8a77003e09dc3a781bc82e72c4c0068acb0b9a2edc5e88ce7190a1e843ce8be1017229dc1ac922f154a0bb40fc81fb2912480204cc00d042214241a1879502e614542968509042224ac04c85cd0a7b2f445db8ce71ebe1e82296c21129ad142658e82f1042200a400f92470fba1d5420485059386053c00d84be88cb1904b1242778fba0846108800d005209dc2328133003e491c3e683a90a0a29dc23c84eb0e463fa45868b0715ea4a6452e421184221f34237441ba48e1f343b34211a42e09dc00f84650a12565c014852d02e654cc2c782f109921e544958bb717d224c45b588ff1252106c28a8725169a0b7c845886505a20b3c3f18009109622a4652823906520842296c76f0a431d9c3e4851f87624d44941850b80223d52284c27700520ea4282958d08ca09dc01483a90a0a562c3ca893116d6451c5a6450586f6435417f82e703be13ee137825088f31d9c0c38ef488b7109c22d447385661b7c3bb44658f9a1194586846f8652296a233c3b126a24a0c9c7446584ee119c00f80291e3e29dc52e84651dea0c9c520846f00161eb46be446f85d20334901446587621194a5944699c6a2eec66244678c7609dc014801f06560ca423383b114b200345278e29186229543ca89eb125607945ff82e7195e430400587ad0f560f8c52684890a0a131a233c7c90ebe0c1418080ff1451119607f8300831f00e401a818f1389116e2fe8f2e883700e401a8d1b13890a861508aa087bb077c889431b8a0207045184277963a521a00ec011003909c61f88c1a83d71914323808283332ae41f88af4816b2b2c56390c70f122b0a00ec52b002a004c99a900711ae463400e4029801a00a402186430052007c05a800d00862cb40428513216a19143e587cf075e0e3c0448c8b097e2ea42b4812b2586104c2bd863b0c8e252464d93272c2224fc49c8c0910e604849a1915c816b003401480430c860224006802900861d8400f90b50546021428986450c761f2c3e79361075e0e3c64584bf02564b0c05a869d0d22191c2098199126e550c9e3912b1292298a0ccd31b15322a9c53e9611127e24dc6278cad145d02d604290b5075e01348f0897a805300a400f80b5075e066205ac2710f9100a605a81eb003e1f340148adb001a021404481992c0e0ebc3ae87612272041c8dd916504ee453447083dd0835066605a94868083006402040b5803e066405a87dc84ef022464580e1010102d600f87cd04ee02d2177c6c71e5109f65338d9f14dd048654b8a9d1b3e2a5205ac0b5010a022400f812105de09f4b0383af227246ec8b2914d11c20c6c3ca83af01120214b0391392376364c4988b6b08b62bf218dc089010a007c05a812104fa0ebcb03913923764594470914d05de1e54498831b16d6364c57d845bac0e1c8c00686750826108e5d485670206072c2c6431b8112) (ReplayFast.packedGroup 6 0xec05380f901322c1c0068acb005e2c4c2e68433087a4edc55c91fd051e2bd207cc099160e029c01d8029003e3bd42048dcf0e460404547810b175215a407c81070ece1dbc3be810d15ea23ac2188457097e19c40a6965720b90436006802f01322b2c58985cd014e2a945f08943166225044818361031228744ee803b003e47f490c8b7f157208e423d85090b5e16dc5209163028607040328639093a132c59e4101807600a404c8ef5021a2ea40808248821b02640538aa50592007c0068acb005e2c4c2e68be106c20e4449c8873067e04ac13940f98076007c01480991dea102413b802f8132029c552800d159600ec014801f005e1f3458680f900561d6c2498bdf166e06f41c7912302561ea453b841308661b541ad82c3216e2ae4115833b1b3d03e604c803b00523bd4a4383b10a5900be04c80a7001a00ec014801f01f2021c3e681eb04fa041c0178ba918e249cc081849112121194320804904c900be3e68b0d160e478c13e8aff0e4a041c6e7838f010e2a94006843309ce10e455c85af0b6e0aac5a987a9005e04ac3388a5d03f640c453b891110ce349a07cc099007600a400f8ef50812373c3e6876701f2042c9338ba91b8649e478e40f98132007c01d80291dea10246e787cd0ece2c343918b0701f218ec57a40f9951e0034565918d157203962848248814f026401d8029003e029c92380e5021a007c01480a700760264072821f026503961d49247001a039407c84eb09de16bc2db8ba916a6040c5208d8b13ae4cb207cd2471dea106c933905c814f048431e8121014e03e40994121814e026401d8029024214345ef864b030d048604c8af5001a2b2c0538b130b9a00ec00f922f0266021c09090eb157201048f380170395048657a843302f9029e04c8a8f007600a400f80e5160e1f3458680a70c8204840dc863b17522bfc3928211091212449108edf12b20f1c0a8825107164f6a108c63b15fe06e40438b0d151e16dc0a891e7157229740e2c8f11a71048600f802901321f34072863b08f1029e0728b0715ea00345658b0d02422ea40e280a715fe4cfcb0d8ab8814f3bd454780a7049107161d6814f02022fac9974121961a0394583800d1596048457f8479267e10cc55c4121887a10ec77a80b5829e12fa04cc03b003e026409080b504221f740e29523051f007c8f18dcf060a089408380870052003427384e122ca16bc2db9163028e1c6c15d41c5816a007c01d809923c6373c10881210fba0c141128107001a452c1478ba92246040c26f81c508c90a3e8f18dcf0fba0c14112808709ce0aaa112c087087a1a1c24491228423007c01d809903d602d60908099003e02d40869246816b02d431e80b5024203e404c410d8eaa1f7207cc01f1fd2190424881ca816b026401d80b506862f7a05ac03b003e089410881210132021c0068d2523ce03e43918755088a02d207cc03b003e08942b38ba90132021c1088d25021a04740908dcf0fba03e40ee921081f3003404194cb092241ec2db850701f10896108800d02420264014801f09de139c27087dd0b5e16dc1129163029217c426282ba8423048404c86450c8e072e014801f001a020c5b0916304a2522493683c68243048431e801f0076026409081cb042219040438029051e31c4939848909223b7a147c01f0076026409081cb042209f4320939b0ac6433a13ec087087a1a1c2448c708423491c2758fe88397026401d801f039607ae8f18cd71b9d072e09080990076007c0dc856708ce00ec00f8099024206e45d4863b051e03f462e41b989ce3fa2090c0990076007c3e68029001a06e43ad849317be2cdc0158211224604ac3d4838f037a104c21986d504561e54495893110ce22740909333282a09f453a41b9801a026401d801f0f9a021c0dc81eb03960aac27384df0712108a155cd2522c9072e00f81eb0372026401d87cd001a491c27584ef09ca16bc5d485670bc2040c2c690f9039507ae04c803b003e021c01481eb23c60ecc6e741eb83720264043803b003e07acb0e828f801a163415541eb813200ec0f5857927bd07ae00f803b0f9a06e40068c8d0f2a24c444e8b6b016a07ac5d48567023a0c3c69691aa83d700343e684131ff6141433c8d530412296a05acac7158a2b2439280b48373026401d8029087a06e4939929c837300ec04c89d3014f10f45d480fd03d5026601d8029003e06e41478099014e14ae1d8817288cb00342c69632814f026401d801f005206e4147817312e63f4c232852a8133007c014803b037202641d88465051e029c7e9852b835a2ea4295844081330a3c31e803b003e00a40dc80990a5b042c180450595fa45645774099803e00ec01481b90132007c01d802903721414295c9d30a1304047fc450588ca1e54006803b1b9e1c8c3e6841312622dac282889d2a1254fc6cf93f68a0b19d456244658c860a3a090c12115450a3e01d801f005206e4147810b08120c02147c03b003e00a40dc8099003e00ec01481b90812373c147872308c9119e2bc89d288cb104ca618baf0f29117e1788e1e851f00ec00f8029037210241478276888b4d842228b0f160a2bcca5c8ab6888b4d843ca892b12622f446d190d10eea36f4aa64409835a06a41398ba8851f007c014803b0372373c3e68767051e492c9338ba91b8646ec93a428f8052)) (q (ReplayFast.packedGroup 6 0x4e949c5807f279a4e8a15cc2b90b0225ea15cc7cf057110fe567893f1286345c598852f0c72039427a8d3e85731a646c385430572144c31d87d103de10bc712843f15a62afc51a8adf150624dc62b8aad1aaa253221fc63b0572144c71287d10a8607bc2b1855f136a25b44fa8a81150e2a445168a85126e10fc53f8c1519ca0fc47338293073a13440c8880d1a2e353c49f90688ac718ec522893701ca190c4d2455f98b625ec21fc9511662252c5e8894d189e345c0f7863b085e24dc02685570c66039c0da8643023e02e421f844d159a153e561889b158d150e15c85130c761f440f7842f1c4a11e60e0863311b22ec423c8adf0a7f315c54144798382045431988d91762236c5e888dd1a2e2d6c6c089b512da27d45408a931522281c71a8fc9209e305215cc53f057211e229fcf870622189a23cc63b0fa211e458b8acf0b9a141223cc52b08da17fc60a894b17a2190c23c9611045a2a9a295cadd15a6510c55f8aad1a9a0cb2286c5ff18a514160728aa9259e307c5f044ef8c123cba26fcec1001a10ba23cc47921ae2a42248c38f069e11b221fc457087d12265408abf159e328c5609055173a1eda217c42f02fe2afa23cca81150e2a2c53f8a9108ce0fc4a14446d9d7e3e14a394467939e2a42232c9af162d115e5708aeb0dc22b92226d0370a66111655d83f115ed10fe568842f15c22b043fd8aae88730e64542442f82fe372a211cd3b1469106e1b087a288333a0c7398103172a13b41db8f9088133ed48a4835087df17e454243c78bf234da19dc33b23b50e465518c1d153d0e265ba83ba870f16e485d435b929a253c6998da30cea2bf45598afb0a021b643ba43438ae63e745c5433b810e06bc6198faa861f151c94080b100322e2ca5a856a860b16048f842d38dda32d2155caf911da2b3c5c681f114c10a660fd8064851f106420e8b2884ab17047ae41ef9bfe2bac2dd8acc833b145c93d419388c2013209ac135160a192c327819d161e16fc09a82f1022a14742fa89490172036c0668ac91eaa339c1e588b510be16742cf8ce711762d7c45a8551189a3a9477084d3032603d441288792b32121a0cec135160a17d4327819d0f962c440f7894d189e095449b964684fb339c135c0b91291097e7e280db0f5a002c12cc4010a9507be3dc89b3071e2a8c325923306f641da0cec135160a17d42c18581156e2b242dd8b590c862bf209aca5b04be2ffc12c86550a9a097c5db824917a22ffc6618b0f0f96193c434819d03ca07bc1738135093a002a12fc25f16221f2c1354277823a0bfc63c894884d72c3c2df864f0d664d8416a82f10a3a17d44c889d91432296c6f2916f127e24e4476885f0caa194c783859d0b3e07a425083cf1c9602bc169425f9296230428e85f50f720e3c6bc8300833b170428e85f50339096632786b326c21b8c372851d0bea15345db886904921f2c09a85c1033b3c4c2cf8aa302560decacd8354826b2c442fa899113b228643598c9f100a04d449b8255189e25344f74135962217d44c889d91432517c5c892d915fa25344a98203040a081c69982ff0606571416f838f01ce20343f381bb026a067212ac04d2096039c180812722a2302a124c58f0b06160455b8ac907e216ec9544225aa5614ca10fcd6f1b29087656794511ad5084679d948283d706bc0c341cb8fde225428a8ea50aa617ac002842a837b2b2c85c817f0a6106e65668add15d616ec6324189886210bc0c3c625001a18aa007c00d001d05f60bf817d0a6105fe28b851515a105f66ff85bb15d505ce12c8ade829b018400582e8828f0134099c0dd0b024814094412195be38946cd410d8a2e2bb2010c8bb176e227446d8453004218e2085c2e9219a037413d80648203265c22694d481f3147480a40e5959e087457c40a783322b2a04cc8ed2181007600e8ac8811b1d74b03403b8db633140468652805f24443bd402b9b4613d45d140298dce1ba4402401f8de24022008c35904760cf2006c02b001a010c321802b001a010c31d8010803b374c5664011801a007c0158011010e010c70a814d1c310046006802b0a26010c014801f003a1f0c008822522b5004600e802f005600340218029003e1f3c3e180110d3a48248a5914f23610046006802b00521f3c0178043003e191400885b90c8e0392008c02f00561f3c9b0800d0a2600445668ac9006200ec3f04011801a00ac0218029005e007c32287cf229e144c00e83b30f86026432380e522c647cc00884f3010612242d585f1030641e405b80fb264e3f2c64d85150abe4daa008c011097e029c8b240e58e32003428985b10b5e4b0c05380830912051c0329501070e0af412a40a78022097c24c4099801a00ac28980430052007c322801d076610fc273846d00560034021868d060500ee9b089791402270455f8acd158e2b245618aab29921ca44a0894317a201e46d18b311bc20fbc0df9072803b00ac0068513008600a400f87c90f9e1c8c3af8b83003a0044009817f0d3a09948b2402f8f9600ae01d801f005e03e40148099014e00ac77a80e5175206b40b9402b801a00ac3ad849317be2cdc14c814722c617c413591c681cb03e404c802f0052007c77a852b0052026477a810101f200ec00f8a8f0c92039422041018c8603e604c80a70076007c07c8101175207ac08180248203) (ReplayFast.packedGroup 6 0x17c0c1907881030dec17480cd05ce3f1428980d70e1a076c03f826f0f961c7c04080850c920942040c15516ea0eec1a8407f8106020403f80128e1b0dec386471f86f60ba406b82e71f8a144c06687210e3e43f2390c37b21aa0d541d381548e3f0dec17480cd05ce07e431f8f548e33064c2b5470fa1fa0d52386d22521a911d64f384748dfb2ec442f900a8d9b34dc360cc3516b91ac607b857b0b5a040c0c9856c8d5f2ac436c8ab48d2f37bc5614693895a14ba344d0550c123972343c0ed18ea3b1a342c5f51b01142e1608ed28027004c94f40158a2e34c46554013802a004c285466f8a8e13044a34669959e173458b462d888a3d4c5754625983e321230ec5bb0bf23f7a158c6df0561186e06085308c2f08542b142d985b21ed2300c3f10a0230dc86045d98ae604cc06d8fea8b5b3cac73981a31815153e56083f115d607bc03c453d89021ce435d452b94120034512450597a22edc28b90390f3a14bc134816b095e1fb440f8505018e0b6c43a4505814a21d226ac0050146484c7cb84d5090d11e62ff85f515260034542443f9cca2542196ca8915261cb467042778b0204cc8bb92a321b213042f7418f80be17ba08ec8770c65012e07c8a38807f00fc31d86991ef61f3c3e8811d031e09dc1968e2507f603dc2bb804b292e10fc2fc8a3708f22a6a21fcaed148a2aa428b81c1087e2f82196c6990c7600fc7bd87cf0fa2047413b832d01ee15dca4b86430a0a119457c8b17157a0394554841b127e23b468b919f0cb1141619686990fa203dcaa1869904ee0cb407b93e10d3218ec01f8f7b023a063c3018605065a03dc2bb94970b1e2f841cb8361127e24e44a18d17176221cc59895bb08f226a451c8a3107e214bc29b8d950f1e146c19f880f067911e631d811d0d3200fc5f0893f1a2e3dec07b8577292e0c9c5268a550b5a35da196c7cf023a063c19693ff159d0cb63e782770fa2063c97a863b007e047416a8479022a24dc28292ef0c0a180c2ff95d5140a27141968a990a560fc449f8939072e0d843c7851b1a2e2ec44398d95067e0cf429b815f051a38b223cc7d10f9e063c97a803f04ee48a42ff8aa917c224fc68b803f0fa204740c782770be6339c05c82eb2ab2455c1744277831e04743e887cf1ef600fc31d85131c4a15342bb864304ee0fec3ce893f11da345c23c85f918e603947a9447995822abc5708d7707e202e466e865887f72c5c2fc8aea84ef11942fc8456831f18ec3e8811d0d3200fc0c78277159a2afc07b8a33038218cc46d8bd10c86153a13bc6990c7600fc7bd87cf0fa204740c7827707f62b7c07b8577148a03940e0863311ba236c68b8bd10a5e2f8428b8aa90a262bb21fdc6990c7600fc7bd87cf0fa204740c7827707f62edc68b88db127e18cc318879d095611e419680f71a5111e634c863b007e3dec3e787d1023a063c13b8d17127e1e841348359176e236c72288b510be2ec428982e908f203dc321845710ee145c2ce848111361ad44e68985209e1eea23ccbb711b614f421143fb8d3218ec01f8f7b0f9e1f4408e818f04ee0fec56984790a264aa40be83f101722ab4174893706b235642114479a3062a621fdc6990c7600fc7bd87cf0fa204740c7827701ee15dc1fd853708f202e42ec894a87f70fec289861707e228e43008ae08c2f28c45578601838240dc31980b911b6176682982e887f717641f88a311fb20fea2ecca391fb2501223cc0f70a6e02e43dc838f08f2265c17f895f18f22f0223cc2e905d60ddc32381fe84ef2c5c56e80f70aee290c22281c10c66237446c8d17176214bc4d98517154e144c575418f8c761f4408e87cf007e153423c8937031e2b3458b8af7281a11143fa88b511762ec442f8b5f13662a9c289864315d62c243da859d0d6a194a0c7c479126e18ec3e8811d0f9e00fc0c78acf01ca1fd468b893f0f3a190c232418f8c7600fc7bd811d08f204542a686730bb224fc49c89431a2e313c5d88b311d5a339460a8e4505260e3c0c791c104ee0c020c7cedd0a9a3cbc0c8818f1d0a0e640e545d98c7600fc2ec86431b6d17c688c88c08bb31a6401f87d1023a1e841ac87cf08f2153428982e90a7b188c06690ac88f318ec01f87cf0fa2047429e854d0bb2189c23c8a2c8bb318ec01f87cf0fa204742ec85f10c6607045228a330c8e158c4a4830101720e3c38645f1823a18ec3e7803f11b62f442f88af91136190c58545f191b22ec446d8bd10f4230541ac838f05ce0bfc18081d90ac517665218acd038218cc46e8d1719ce16b605c83248a7b5a6429e8a451fc22b3a29ec31318b628cc29e894a8b571e841e087b8823b3dec34c87d10f9e00fc31d811d0e4619144ab85730c8e3e944718917124222c42ff8366823b255c04dc6450c8e386404d8083241100fe31d811d12ae386401f45a9946e0c9c529458593962c5a15ccadd0b7e2b4201fc2b90c7604744ab86990f3215cc6a5810f06060854322803e823b0ae43e887cf0d3218ec2c281ef0a261e64a80811d06060c042d48217270916a60f785130b720c0c1808217199216c22c2c2b90fa207bc28987cf0d321e6431d85850abe158430c8eb9060516162dc87d103de144caac85b08ac725240588bc08abf00b466482ff06020854b2f8019130d150e2dc8add0b7e2b44ab28b6112410ae615c8f7a89a3)))) (q (q (q (ReplayFast.packedGroup 6 0x219c4bb80d71546371454640d7929a23b436c8658812f035c99580d70fa2003406f8b1102362bcc04b83530ae615f45b08ad925d21c345c892d706b6517a04bc0df0fa2035c53a809714b610641858a8c812f160477f80cf01be1f4408d8af3001a2c4406b8a750bba2b6497484d10c8e517c57e8b91129a23b46998c2f156e025c91087af0dae22dc52d44d18bba16042a08eff019e0f6c03f411b8bba046c2c085411dfe03645cb411b81ae0d4c2b98b6102350d4e2ee95fe8237190431f807e81bf035c2ee87d1001a046c2b9858109a23fbc7b38e47005a3f3c31591b516c2037c84f8b8300be0d4c320825096c3177400b8b609707037c84f939689a3046c2be8581170a17743e883e3255605240a88b971ed216bc2f9870d28be254459884d08e1b191c5c144d18e1a3dfc607411b8bba035c2a08eff255605240a78e470386046c3cc812708d63aaa08dc00d01ae2e142ee85412556053c77f8e470292070c5cb84d117321c9c08d8ba5056a4a6445e8f2b0f324bbc07186d71bcd2e9677f80d70bba15049558e4702362e140a7814903862e5c5cc83e30e4e3cdc7958a55294217fc7bf4b998e4e2e62268c5dd0a824aac0a8800d0c8e19142684b99948e273c5374b8581ae17740068a7b170a1504955814902a22e5c57c8a6108aa4a6455e900507f22c0c323807e970b00342ee85270ae616042be8c73148a2af40e08b991606191c5c24b99801a140406b85dd1ada34bc36b86d911f21ebc57c8b3124420df431b84070be63d925cbc40717b6488a5c2cb611707191403f4b61801a05445b08fcf005a18ac8da83c488ab0ad436c84551f052d569758b550b7645a45364b5597062b9c54688b116aa32aa5c1d2cb14fe2a141f786cd150d27fe6ff89fe96ff325c297870714712df65398a752a0629ba23bc47714890d965be836514552df618f8b79864e291a5bbcc5f23652dc66ab90388ebb2c3c5218ced15751d6e3ad875d0025272e53a89cb14dd2d1e5a38ac691af235c5674b6d947a3ffc51d4b67946628fc51b8a450b76264a59eca3b15c62bf45628b2b15662cf42dd8b5b986a33b25a3ca3d15ca396c5394b3d94762b8c9448a709677120490f4b37883e3efc644498786020bfc4c3801704352cd62fc8ac096572b8c28b8ac496332abc28b8aaa93f72b549168ad693e72b7c28e8aec93df29345288c8914ad00562dd801493cf29645268cf514a102de05b807e820b2aa41618a7a807b041401e410d821a2b3a4edca8b19562b924e9c39f2755273e36c8d05121e2ec494c9503071e0e645318cef064e29ac7398a2a9397299c8608a68938f29643708a54938721d40e986788e0f1c1c51949c185fe428418147f78fee33b24dfca390d3a2a1c3438ad30aee10dc0248474887f10fc4d949bb94d638c42ff800d14f526be0768688934f17d46cd447588ea159a4d2d0c30b3d264e2fc8e629307337c4d9497f81ee2b6431d92d681a3034403f4973a0622aaa278c4f1030d164667681c10b2218da14cc29905cd087e10f903092bb13b40d7801292af199c2a4493b9aae3fd2496d3fb0f311d2e3a5874d00252486739910f184e1ac248fc72f2b7a1dd2387c0870e1d24765368a7b14c629ac53486090b8a350a48bcddf18ad2426260854691f70e9481248f78b02036c09248f18d3a34f2471c0430243048446bc5bb15d92356730906291a70fac1f980271a66145c60c872d183a20ecad187b503a6252c4a7886911fe368c7cb859d1eea02bc26987e710ae229424386d91bce2e0463e8b8891a316ec5ae48cd8a2e2b9c5758aaf1f7a2b822a7cae70a9e2b82463cafd15661b3457748b1956e2d7457948979fbe28d2449c355069e06a41dd48818e5a425243fc99b0c6204ec431c4cb1101213641e904a90970eb41d5801290932aac5608abf085e3fd46b98c88908f177c021484181a601fa409c9f316c201fa407cc4f1a2e10bc0be948c811727ec04547e1a19e02140d6951681631904175863b219e02c435347df8b7e1f4e7c68de48f8329143938a3c8f77291451b868914691ea657c85f915c11e9e2dd8a848f1715bc2b484370b191d4e0d8892c8287050c2da47518ea61d4400947818c122baa3bec00d15a11da65738ad914ea28fc58785f5038216fc6ae4767a38e1f223b0c51722dd1d668268b9d20a91d5e26081850bdd1d3e42f89388e8f188430f801285271ed414987b88e7314042df87e08e43182496d471f9af62b22387c08907751c1e1f88a308e0b30d429846cb95ae0d76a818a5081070d74041837b0e090d761bd808101060d7400b82e705d207ec6c5863d27690d76041808106f60d7206bc0830032005c3e582a701ae2d8487b93ad0d963a621aec35d0e0b0354174410b947a2b94545851d1b01020e040837b0216020c1aec2e705d2362c387408386ba020c87d87170e0a0dec08580811b1619049da435d810643ec332903a8217020c87d837b06ba1c54085435d86ba0decacd435d810643ec36b87d10f9602041bd90d506aa0e3c0d482e9021642ac38384b9098616bc85d8f590be600b42be83bb12fe3d547bc864504060d745888b0b16062b7c6b68abc86bb2e441ae8bef129a236469986770e1b28ec57e8cff1565020e3e5808106f6035c83e80832b263662041c2e703b601fcad7863f0105035e2ee82a68107) (ReplayFast.packedGroup 6 0x4d60408ab700ea2bf400687cb15ce2c3c09a8c851bf6418a153c96f25bd09262c087990cbe01d40408bdc8327040c1a14191870a230209ac00d0b7e2b9a078c59f0b3a057c1e78b4481030204588800d15ce54247788af3269a29d409a8ad902063bbc358408181021ec43cd85831259020658780f115b2296c9a68a7501021f2c490950681f7040c59080d9032603da078cb0f29ee15342c180751de202045798aa30f962c4497489b31296097c0218cfd026a2b9a03ac075269a03c203ac35b00ea4ba407d8bb711b622d442f855117622c4456c81151432276456493231d8e24dc55b89b3203a2a8c1538ae70b7632ac7cb829313363b842f540fba69a01d407d879703222bcc3ec80f1159229d449b807516220d6c56c808115460e5c4bf850c832303ec1ad934d01e22b2449b8ab715b20fc412487f515ce285c093c643012d03ee1ad934d01e24c8c5648a75126e2adc56c8f3515e601341f887f50a66285c05c814d1fc903c653a893706b62b642c091771e6a01345738af3026a406206cc301024e04948a880d9038501de2e68625032101d60068ae706b62b6403a95091e6a2bcc52d813529e901d61ae8331001a2b9c3e58b0f0b7e0d6c56c85f50a3a045450c89910b06160455b8ac901f62a341c288c111b6412c03a8077214639dc07887f5116a345c42f893f0b3e40e409d836f1db50e165648ae7161e16fc50c8991176e14140be40fb87520c0407d925486bb003457387cb161e16fc1ad8ad90bea2a8c1ae85830b022b245f0893f1286345c6278b3100ea1fd21aec00d15ce1f2c5878aa306c24d3458785bf06b62b642fa8a75126e013479a8af30f4204d449f89432032345c6278b3100ea1fd4564435b8422542207eceb701fa49521a9c5bb07e231fa172c885111a214c4068b4b00ae2e242fd85251e250afe3cc8097001a3d8a150c0db1fc908762be892c843306fc31b40df9bae037c6794105873219aa079c0970fb1037e2f984131f55035e1cc8a7a81a711e4541409b812e026600687d8812f025c172809b01ae1f44021800d054e026434e80d301e6037c3cb85690ace3e9c13940d38c8e2f0434191d48133035c024809705ca026c3e88043001a0a9c150870d013254043cc855f23aa362c2c3868d04ca16da04cc2e50132178404b87d10086003415382a121f2191c06b846d2b56087407985d701a6104c8f482bf09ca022410c40f3801a087408d80f302090a8615080d712f50a8606f809705ca026c06b8043001a0a9ca8086471782257c6c58019269e12fa06fc35d012e0264172809b01ae16e43e88043001a0a9c2f986190c2a004c06f821723aa191c5e040df82363a244a88b3120a218cc06f81c1147d035e04c8b53012e010c06b83812c9a1c32082c00d08da1344072851506a503965568ad3020a2b5a06bc099070a16e43e880970086003415380d7054218ec072848d06b639b4a2e911d15ad123655f8031152e17fc21f435b81ca0d6c55192e92646390453a435b86b62ac454e92ef0833140421f435b8e4e46347298a66820b4d7c56c40e59616137c08280e481af0e143e88097001a0a9c236812f09a24e9a04cc09901ae025c021800d054e003438680fb06b50a8602182118af62c8434080f68133035c04b80430132084434a80f68423003404b82a701ae1f441c2951b2a12037e10882a10d2e037c54b421188da239c5ff8bb11222084436c901b1ca22982150c46d0542463c20c8727218212321a9c46d0c0238e41a940f381e612e41648a9715462a749af8a9489732a1c5408a8d26be29fa072c0e51621026600680d7070a1f4404b8043054e12e431d809889a32a845518a4b152a1c9c968901a813311b404c8aa115462a74a818a4a813302645798f3b091a2ac204cc21d08da18041a9841909a2253404c8a588c032a34974932304591346a8196428973003406b8385012e0a9c3e88b0b16222aa426f8a93059233ac072caf901ca4aca1c2c097126e010a1aec09711e2010a1a9d01b28b9035e04b80d705ca0d4c1c2897a81a726fc069850d06b9123610f8a5488332ac455a95031499046e5678b0b02362c421c2c017001a0a9c2b1800d06b70c0418191b518490d4e0068097054e0b943e8947a85cb025c675411b948a2af457c860114c1037e5648acf00622a048778d7081af025c386804281a72b5c51e86871515026e3e88097001a0a9ca3d40978fa2003429385dd012e035c7ac90bb1fde16043cb857d28ce11ec06f87af0dae046c5ed871701ba034c7b285f3005a509c04d82e516162c446398abd1ada2c0a172cb9128be252c4a888ff16621aec828411b8bba025c06b8fef28ce037c3d784b91eb216043e882e51c8e046c5c142e58fa2035c04b85dd01be1ebc7f7946709721c7413d90c881bf035c7ac85810afa177404b8fef28ce1e5c85d87d1001a1eac06f867105ca4eb4ada848d00fe078432389c12a0a2f3497242e58bba519c7238b831a42046e7e7962881bf060413c82e50709035e04b85dd0fa2003489a92ab1dfe251c09585810afa419c06b84070c76046c00593490c82433c06f411b8bba198c3d740dfaa0a50645c88e9481af177404b91351dfe15f47b485af128e3c3c0c3800d269e17cc955858120ce04ac1f187d10cc6439c18087af06b2348417581e51966003498a8e891296)) (q (ReplayFast.packedGroup 6 0x16042be8a2f152a17fc20f8ca11e8e1d0c4b78c4f1a66154c2ad8f510cf202b40758e7d149525be49f90690bfe25346918d4e805b292c1c88a9915520b7c54f88b90bfe1f440168a9b0a3a087454a8c5505ee2cda016c2df11720e443e894f922ee1e64624802d1992261a1c8d663149653e4490866c85bf2aa445c8a9f153a2a8ca68872d154e0b7c54d80970bba5a844df8a990ae642ec4b7918707c645ac24a865728d2239c2098b8f072126fe54f88b9012e192ca898a950afa3d6477f8a4b07f2033c33642dfa7c22a745518a9f155217e439687b5129a34cc4a78da312a22cc44df85c10722104c74e8c4f117225c44fc89b914965a7cb1d82b52b523db45ca86ef0ef22a6479e880520960b7c83249bf953e2aa43968e9d12e227e44dc86330c6206fc0dd84f9144e1ddc52586ef2b523cf245cca9700862a6c28b89bf155222e451785bb0bf207047ef863314ca237446c8d171762220c2f54b1f8bf216ec28b8881129a345c469852e9173010c4df8aa9152e2a6c54f8a9d11722c7c2dd8cab129a292c68b952d01ee2d7455186a515292c7e45c89bf14fa2484a7d48b9937e2aa454f8043152e2a6c54e897113722a6430488b9152a4db45258aa30bd61cb415a894d129e25446998da3166256a4b1d87790d1a428c77d49bf80862a6c54b87cb154e171454f87cf154645847a689411b46292cb1d89bf2cc92a2e2c18577145e347c54c48b98c122d6446185c50e5a22e4553437595362a7c5518a4b056a1cb4531894f1b461de494a84f50d463bc42be840506e92a0e31e809694c717e42f549c194960c74532803f13810ace1f886ef056640d44888cd8942f2a7455182b5142e0c745328a63154e4584b1c8dc912260d644768cc094c71f2c4e04a17937e2a8a4e0c329154926fe3928aa10ce6598223ac57700921a7421b847492df591c04b407d8a4e00fc021807d153514164b885170b7614c43d0816b0a5e1e7425789f904d2327c450882b0b3e167405183cf027625fc0ca818b0fe21ad43198aa311b623645d887bd15521f3c552832b0a09220e29385170b7614bc298897113f21f44553803f153e01f454a83f1164a2a7434f863d1542220ca9c80f7145e070431988d91762375c4b748838b76145c4608c4f17a221a446e8d670f421e742cf863304d2028c0c5928c80fb145c3e88aa7088e16fc3b7897113f200fc54f8883116a2edc68b885f11b624fc6b3859d0c621e843ce84a5099609a403e48838fa22a9c28b85bf0a5e111c3b7888301e224e44a1885f1662167431884ad079e132c451c3f71be2140a078ca9d154e145c2df852f206e111c4b889f913721e843ce826902d612bc02b888d0c8218fc1fb8ef1013e001c6948f2701e1220e3e88aa70a2e16fc29790370a4e111c3b7897113f238d41f5888311362dec7e48c9f105622844bf886911b6252c45187cf0c1a2aa24bfc5170b3e167426a813b00e6121a441ca970b8a145c3b7893f1272250c68b885f166240dc29783f107e625dc2cf859d0146057c34686310276132c2818883106125de2fc896f8f9e2aa24afc5f30bfe3a0c54c48f7976e141481b48b98fa22a8a429c6450c8e25623eac4490a5d1eae2808b0e8ed3568c75740f1804603c2126c79b04990a9e10882a682fb149c0be474d8f621f5238ec79b2c211c5e3d88ddc8d4f066c8ce435d8a9a0d72133c74d04cd162e0d5858a82ab026c00740d58296494a03fc0d500fd05160a2807e8283050403f414b829601fa084c10900fd032e065807e819f033c03f40cd819a01fa0a8c15100fd02ce059807e813f027c03f40198032055200bc01702a9043e00b810e803b2b1454b871f0039188638b86210c3e303435347178e2e1c74353c30112be1a9a38ec3b118191c5e38b810918b91c5e386808722423ad4867470d9ce6040c88783b1075e4a6c75a93808adb10cc2bc856c8d1b16ec45c46879ade336a342c5170b86129c6ce408d811202140c3808c8d0717d451b467195d617d456e466b80ea1da2124c249148918ae2fa85011fea18dc2df83a28c4b16fc300c51d0d0917ae3da89b32781157e03a8a3e849328c41248e8c89cb48c458b40d781ae298a268ca711cd64c5c83744b99492393c53f448d856a11e66e38cd887470704521439599122aba1c2ca5306222a121aed359291e155c64480ed14610d6e304921c860b17e452942498bf228da0dbcaa9152a544c54c419192f206dc5f441678a2a281a09ac54d0bea0924974412982ce05bc3194075826a2b240408ab7025215ec56c807500862b9c2dd8afd083e41844608bb70fea0fb41f285f5189e253446e8869189a04540c88b110f960e120c8c5f50b76145c7cb859d2146375c4d980a310fd04a6b1b8a8d03222c4403a813500862b9c2fc8ac90b76020455b8afd009a0a9c56c841f1826313462780b911ba3f4409441918f9604d40408ab7060a2b6403a8afd00862b9c08a819120c50c16a848075026a0204153c103009a0e8c2d6933083431824983904c826b068453a8135072909260068ae6834304d4040811381b6013409981130bb240642038fc52a160baa089c8f70b0235940d083052546044a09ac581049204d458f8a74826b09242c0813515b2258c74080811f9a01347954135826a020403a8249060a16042a687d925d23d64573851d054d) (ReplayFast.packedGroup 6 0x204c0a888fb0b6a3f3c00991b511d12996081887a88cb1e6c2b98dff08ca010c531c03f0fb111962328dfe945f28bc5ba85b10b6a13a40094a2f829e2d8a50bcb3f1911271e03e880d201e3e624e0ce47081107ee17581fb17ca0ba2440c8811a6a30624abd59f0c96123c2ed87158b6a19240a843819b320e0438a40dd81ba1c566cc81fb05da0b7e32082de81bb43ec5ed871501ba255c61449bf8bea3c0482549a795ce157c72d8a74906b20d451449879b1a4434a374977a3b659042058546882310444b8c387129525be32480cc92bf05d40f948998e62226247bc22b06a9141657791df1562141457c42f7ab1e23cc4a58ccd05ee415a1c3cbff17a2194c3ce83e3070d23969b688c3022644ea461cd4b26da1f3c02681331fda230c2c095a714e229ec65080fb14d5230e3098b2f127e34cc2c0831d14ae298407d89e6913f130487342918cf20a4433a47fd809a04ca094c5f50b7e24ac494893317a2154459887a104d221a428e8557025218ccadd88750b3e06340558c9f06664a2a3b6c151016d1cce323864502111cbe32383c48c271e6c1c8460f8f9e04ba2e8c5c511ed119e021803f08cb144c22bc12f0059114e3098bf287230e449b0845314be0ca4188831d245e119c53c803f26da2c040268abb02662b3402187cf08ca16b49ce8e2711862b72229c39126c2271c22b832906220c74917846708a600fc9b6804d15622bbc9b087cf08ca477c2d6850599422b4a22bc9c707224d84370832906220c74917846708a600fc9b6804d156a14141c78457158e04ce06d858102663f9222bc6e115f64d84293804308ae1f3c23285ad03422b5a282cafb05fe39cc1018ad7083e19e44798bff176e14140f28cbb04f22e347e28ac68a0b0bac65f80b900862b1c2178eb28723550c4e383270721114e6a88a6e872328f43708a3883e707cc0d3801683e752b40d3801883db18c431984ab169d030e39787711d923d5a023c3f10eda324c0f881f303da3a443fe8c9f096212ac29b84530186011a03ec60f19c500b601683910d3a174403e88e50a0a2a9c8b0879d12862cc4399889f15351cce00685050ba21f62282c02d0a0a1ccc54b85170b1e00b41c88937145e1a743cc85770f963894472802d0722594c53e85d10e662a5c03e811503823f7c3198a6511ba11d43a18d1704d709ac29848e58c7600b239ac8db1a750e46b29802d14fa1cd41c88aa9152a17445518733152e01f40168a990bfe34dc46e8d170fea0fc431d8a9c87232a544728a990f960e42472d65314fa00b439ac21127c10e462e88aa30e662a5c55387d9001a2a6c2fa83908e6753ec01687330e6a220e49b81128e6b292c5178733062e29f2399c02d127a03fc5178733007e01f454a8aa30a020f8c5258e9f113a237c67640ff927a160406d804d024a04cc6b280ff03851cce01687330e6a19ec2a4477b85fe0c0c0d691b88e8708543364735805a24f454a803f154614042b98a9900fa14ec17482eb06b209e49038d9915362a9c2fa863111b62f443d1863b22c11cce01685470cf7191c322807e8cdb0bfc18181ad021d1846325807e80fb01f455185d1938200b2078c5490a8216046c6407d805a03c4554866d00fa17442de86108cdb00b42e985c10c232a9c282c127153503c60068743153501f603e8a9701e22a5449e802c81e301f454b85010a0a18449f085810cda06dc016897113f226e40788f35153919b63b7802d00fa2a5c9f086110a02292c5d186d7056a160428287b10b7225c44fc89b911ca1fe479a87d9153a03c43d7839d03760d641e4461180fa2a5c28085b9122624646048b310c2228bc0e086370be617fc54c90bb1f560f8c7664611888e01f454b858114960134b31895f0c6e06d46b294f88a0b111c3999295121e246459887330c062ec48e68a7d005a18446868a9903820844517407d8a4e16eca54807d153506de3028f1a81e31404513867b0ef61cd440682d280fb049c016c1b7152e010c54d85bb00fa1dbc0168505036e010c54d8a970c9e19b451781c111062aa44b788dd11b6345c5e889770aee2a642fa87cb01e125de016892f0a0925be0db8043153600b428286a3113f2a2c3cc48838bf23624531466d8a0a3bc4016407d805a14145518ef1036e010c54d8a970fa22a9c2e2850512ee145c5178fdf00fa2992282c5051546598c54a81b700862a6c54b8a9f06ea2a649f082a78af60a9a282c1b700862a6c54b87d1154e171433687cf155217e444188b5176e345c5d888db127e1ee428286328cdb2a540db8a9700862a6c3e88aa70b8a00b434f8a9f14ca53544ff893f0186313c517906301ee2a62282c3c120710e462dd8d3711ba236c68b8bd110d214121bac5bb134d06deb31802d113e53ec0db869f0f321f3c1c841b7913e00b454f8aa306ea003431e81b70ae60afa1bacaa3113e261c0268a95149600b454f8375155225bc54c82770cd9261e01687d10c7a025c1ba87cb155125be20f800d1536418462788dd0f963fd42df8aa6917304241a1489f926a00b23a1c5bf1b1d0e462b98a99155217fc54f8a95083e00b4b3b8dd7129a313c699855b113e2ff216fc63f00fd02b62df82de805b00b43e780ac85bf17d46bf9062815b2a7c525802d142e5992016d66307222a6416f87d1154e2a7c55488b9153a25c44fc89b9005a))) (q (q (ReplayFast.packedGroup 6 0xa0c1d483af0762004c31d843526c224f438e82650f8a250401584f28507011401d8723013624dc08d87c90c760c0442981eb2a021e642be808909a237fc08d816509be07ac27187e5007601144ae91e9292e0a0c97844d18076011426887cb126e550a268c165008a00ec25cca61126e592222ac7cb15d511362f88f2e86a73bc42eb403b86a61f2c022811b08aa059426f8353001a1f940f7803b089a2b1c5848c010c762bc2226c1ef089a293c5288a5314be24ec6de444d8a020ad402d8add15d619c47fa88db11be21a46d1859d0d6a2e8a02dc6db089900ee55a89bd13fa2aac5568a4d155e2aec395872900b617d436d8dbd0fa624fc49c8943090611f44768d1710be2cc4673859f21461a34051880d0076382222ac09b258e1154b2e448d864e293222ac09b06a61f2c963800d02361f942808455147a28a451a8a37148618ac36d910111bd11563f28501001a046c0e0832714b2294452985f50c6e236c5e8800d14a637d43e58a5e86a7059404d835307db2984963964886a7059455e811b15be1f942808045159e1f6404b8aed1cce09ae31d8af88237011431d809b008a2f2c07b87990aee046c00687cb26c207bc22a87e507da0d4c1358ac715e22ad47de8b0884d707bc1358acd14662b0c555958f11b633b2135c4550c8e23341354353a6c20d4c4e58b4687db4d840f783ec8237026c3cc85770af6026c5e5816502350fb622a83ed119a2dfa22acbb71a2e236c49f879d0eb90fb65668a33218e3f6a1a9c1ef11de2d7c5df89410f3a2bac53c8a431cb62b32158c573128e227c2a340458fca059415880450f962a52022c04502ca1f941588725001a026c1f68a3d01ee4b1c3cc83530b062ad21f6c1150fca1c94a5d40458fca0594158800d08aa2bec57186db07da28ec02281c115aa17d428e86010c662a2446d8bd110d2106c3d1859f153e0d640958c1687db1f9457d86db02ca0ac40068ae308aa026c07b92c70f322b5489885830bea250c87483ec808b1f943928a3b0fca1c9452b81650562003457187290e56026c3cc8577008a0fb222ac9b70b7e1c9457142319a76157a0f3c51710e905960b2855f2af605942af87b103ce0c7c76741e782ca12e4587809708aa026c26885f9160a1cf439f855f143226444ec80830f3200b42b9857d072e33ec4c18ad9228625344a985c10b7a14743ac8c4f091a039c0748f51101a2c9c18187e3193e296c1018231059e079c0eb44d182ca12e4587809708aa157c87784d1010600b42dd85f9130513463d88ecf02ca12e4587809708aa43bc28b861d0abd12e63d88f72891b344c5ce8a0e88f3191c03f416598c21c9c3d8816501364b1c04b84550e4e2e448778479091a2b5c49b91431cda399c31d8ea8891b43bc04b8455172211e42dd85f90e4e084407e89db1fc6450a23cc7270f6205969ab87c08137059423c81651722296404d869d0f620134a5d8133063a3b3a22acae70e4e2b9204dc16521de1ec422a8ecf013652ec0b284798e4e1f92112cbff176e089432b409b8136020c016816517221a7404b80750e4e2b942fc8e6d0b7610fa22ac16517221a5434e90ef08f21c9c52c87b1064628f416a809b012e11541088b5488f301d4992445585aa115403a932688ab059487787b117221a5479d869d0136025c3938ae515ae2ad47368e66885b16ec45843ed95522ada0b2c1650f96026a1a9c7250e3e2b941ba8ad685432bbc578872515e505965858b1105621a5479d86d90d3a2af4530804d0136025c5768353159e051e2eb813308aa29ea04dc09b028d011602285010b7e1fc449f894318122cc42288e9f00663fd469b95bb079a0fb42164147828e1a549b087a502ca2c145848af1156a29641508ae482cb051c34a93610f4a1f940b2847914be294c5268a470b7e37944a089431b462cc46768ff5145229441088309097111e623c848d1fda16fc570845514d911e615a8479091b2bdc55d845514f111e67f6844d88f21fc20b2c1470d2a1e94026816514be294c5268a550b7e3ef490d8a4f128604cc5988ced145105969b0804d02ca2bac57b8abb06a62b34099954287db17ec5cd416582ca0c9c51c8a3714620a86246921a82cb0ad40268133226224fc4a088ed1a2e368c5d18cd9218e2abc5588b1902d2079465e844c828f1e945c88a950fca2aa45a2804d0562003428082a115f6295c57186db0e521cac2df82b50fee13440b2814714750a86026872514b22b941938a3d265229cc0a38ac706ea2b5c2d69642828f16040a382a085634014581416595c616fc36d8b2b158a44c449f89411286016c68b8da316620fb481b82b11a6e18e42fd81651d0d2d163d286aa95532acc3928ab4953755ec2af4a1185be197c2a347a58f4a1f9652d83270abd1e9635193610d3a2a545c887e516162bc452c800d15ca486c49f88ed0caa22dc0f28a732a360bac05c82e706b229641938a3d197e2b1c3d28d0715ad1f9635193610d3a2a545c887250e521cac5818aef14ae003457185bf243601e449f88ed2b0605a484e81e52a1a1a740068ae30d462bbc90d89431662295c17587e515aa0c9c6838a3a8fcb0bac05c82e706b2003457185bf13a2284422385f50a3a1e943ef8daf0fca221254acb01161e1c945844a8b8cf65402474c64911d1204e4ab864b071e2f2440948e98c96) (ReplayFast.packedGroup 6 0x1754719405187321d62017c9ed005e1e92027c5811d063cac0d2817a805f00bc51087bb00ce01a4028806b009e014c1148e87005e28843e88a190e5a3dd44878bb1122634cc60c8d39040627d468e82fe805f06840178a0514321e6c04780991411023e0498091012a16fc2fa89230db61bac0f88a14805f00bc60481a11432019c034805100d6013c02982291d0e023c04a80eb144a1cb40cd8f75141a243c48c8c7717622cc44fe87b5223611442f98a0908263eac02140eb8342286404980950f6214ac2df95bb11be368c3bc87b10a56068450c802b01d6236c5e8921b03e318f450640eb8f6214ac2df95ba805f00bc4f881a11432019c034805100d6013c02982291d0e024c048809511ba244c3bc872d0a5616fc31a85f3064e27a418886b113e900be0d08a1900ce01a4028806b009e014c1148e87012602540178913127e1de43968c590a5500be01789fd00ce01a4028806b009e014c1148e8718120c2c4fa81f101d60a9c95640eb80ce01a4028806b009e014c1148e87005e30244fe92ad04520c2c4fa81f1005e0c8c02680ea8647302411496210af607c619189e8805f1e6c114802f0aee15f42c183f9140a280402189e903de103c46e402f83422864017892f141900be049809503e21bac0178bf48343019c034805100d6013c02982291d0e024c048831d13e20c9c18889e913ea4db44fe804d026628040218a09034240e449f894518121fe41e4838f1ce64ab20d0c31113ea0c9c4f4806700d20144035804f00a608a47438359077a0d8417389f90eba0ea451281a1140a1ea639a81d9221d1d7617382ff03b2086c044829d01e50fe63cd8091012a1ea42be8639001a07ba18bc3f90a8100be5ff802e84531e94028805300ce01a4035804f0c762d5c3ae81e50c862634114884f10a22ffc5988e4502d2288404b87cb141217e451242298c761d740f28093011e08a410186470c8a08044a4965f019a0c0c4f4831713e91eee3e58a248f131f2c1d8475d8eba0bac3c4864306522874028806b00a601a40278067131a024c04a893701b600fc4fe8a01143200ac3bc891311da430431d8a0c8f53289472295bb0bfe119450247a5865228723c4c32713d11d7618e89f089b73db4102867909b610a2393d03d0c650d8e1b190e28b0b27744ca8b2886c700345e883630f4216141908e208b0b1614393875d17a2441c3e787890dd63cfc57045858e4e259c5e883630b091d763ae872792ce1c9a2c2c79b0b091d763ae8bd106c61e6c16a87a103de16041b2475d92ce2f4401d800d0f321a7c3ae87899e7e2b9a3aecbd106c6259c01d87a1001a380431e89b68e6b443c8248e728e530fe46c685468e4f003401d471f82a20d5227cd3cd1d3216d2218c4f90bee18c2155c57125463d2c2a38963009201fc032843105551c768e280b68d1b22241fb4669870243c2315c42b1ce20fd230ec5fb0d1917c616788648bb313e439487888b0b16143d08b16828706140c08143092a02da2ebd5292aa113460678546897305442da95f7145d0d6e3da835b0f6d10d63d484350bf20fec0cd8ae288e32b246fc8ac6886b17e4573435b86b610e21f6ce13157d0ec63ec80d981b23bc41b2435394a60c7453641658fea0f8c3188c431e5d02864a88b31129a313c68b87f517d242947a28ed7014239a208dc89714d50366541803b01063bc4351863d02ca18ec320897b0f32433c2bb80e7085e38943dd85eb129a313c2ab96a28077298406c811b00750996132921a8077298401d9010850700fc23a403b807600fc141403b94c2539c06c835300762c5c10e892d159e137c02188d70b0635d4712873514890d4e06c8577125a00ee3e8964700750aae25e847084cb4c0c49f40d98bae541406c8acf022a099455e82ab16220d4c4718b0286a7045406c82830557099455e87d1162e19a41a9803f14f60db46c18a7b157a18ec15543538fa22c5c5678adf144a2674581804315da418c2e888c081b301342c092c706a61f4434f8b171186192406c864b1f450d4e963803b050618f435542838c8600ea135c0db03f5099602685d704ca2b3c2ec917484cb175c5308527054e539a0c9c5731f5615ac0d78976828f033c2a241218352005a086ca530dd6410a079c34f074e0e9400940459c6e167201dc0f31ee62c5c01d8acf008a175c5308b0b1606025c015810d15be27cc71281211b662af2090cb0b00562c44090893515f104862c08146821b1604588810d02422be40a3c6d913be097c53d41218d462f2a086cb030b022af402681c5152603ae0c98e831e56258c7e64045808a2b3a074c0eb01d22ca2022cb1107da1a7455e869515f201345308147161500ee293810d00762be45858b110db22984015950513be011201dc3530075046e7789648807704345818527162200ac55e812114c200ec0e28a92821b2c2c588802b04d6463425c8abc808b29ec041802d14c2235c0868aed16221b64512899d13ca3414489890f11da38fc32a85f32352389201dcabd14c20a9c1938b66805700ac08d803b008a24dc914402b89a200ec02287e502ca00ac530800d14a617d42df89371452070431988db17a2486c31d8a54805700ac0228937007500ae015897a813702240428187131500ae268879b013213443cd87d909a21f943cd803b008a026c39189370092)) (q (ReplayFast.packedGroup 6 0x2676320863b1cad260e4c187b11da126361848a8493170c4c542498386a6020c016879300d6294c1938a371de22abc10f87d10c7a00aa14ac1ab19ed060e0448085030d05360c1814c83a7074c0ea829492ef21a446042559e263c9c12a4721883e1c82403c2390466201a4aec5f30b66389219dc33b0685255e02b888c914f229c18049558c7e24ee08490ce924701fc3f091b8921701d401581c484d71604135490791420692471c75d121d235e3fe825f8afa097a466c1bf0376201a1dfc1bf03760efa343c6871bb1164628085909197187c8d748c981121d5415d418f80c6063a458c3a91196305a44fc07f0a891b2e3658ad2826b04d456c4763946a33fc556404b95c2012c5434711a7a2554a350c5e50e221004adb468b8be617e46888ae88c4b28fc56c8ae70c4a2a320fdc0db0aea07ea28fc3af0a3d16163508ee481df0ef4077845089f31f24183868b0435133e39684cf0f6a25344a58d3311fe19d426989aa829f054427c40b58b0a004a00dc763016a006c0a78085113e06c41e2489f829e02d41f085b68ec7192405a4585874e0f120a1c6130f3902d60a781430b62177400687d7029e050c2d885dd1bd200347da80b5048e023c1bb8359074e06b41c785b900760edc32580b7019e5a043d0893917621ee40698c5b0b09050e05a81b1035e54540a18f0e816b021c05a81b1029e0d5c0f180d48287053c1a88fb5091e1d8c0a180648e3f18fc320871e91330c0c180820314251cc639886be912f07dc7d190ce910f192c86582470e3d21b637486e70349214656d94a70bea0034574484f8b4a168435885c104511bc60df81bb1bc606920b2cb3102c9019e4348bd103de1fc43ce87a10b3e167437986f102c20f4c269805700cd210e23283f8872b0e54571483f89fa20c204ad3630e5a0252409c451034920461de81a48b0b0c24535420995aa2b8c4d78a3a812b08248e887b4801f003c04a402f805e161237cc02f0df1011e007802f008d028600780a08ba300bc2e840e9801e00bc07440c3805e003c06141ed801e00bc0f6480d801e00bc4e34809801e00bc44c42e5801e00bc1724807805e003c59d42d3805e0b4a147c00f005e0a3a16cc00f005e0b620e5c00f005e072a402c00f005e3f52401c02f10851fde007802f1d850ab6017800f055900a60178028877f003c01783be833f00bc0cf4769805e1da23f7c00f1c851fb60078f6e8fd7003c0178e9a8807003c20147e9801e00bc51347e7801e4a9a3f1c00f107d1f4e007802f2b7d1f06007802f1c951eee007802f201d04b6017800f02591a9e01786a682e300bc00781708f4b003c017890a8f0300bc0078d968ebb003c0178e3e8d63003c745465b801e00bc83645d5805e003c32d4565801e3b122adc00f1d2115560178e928a57003c0178eca8a23003c3f54009801e002227ec00f0fd111de00787e288cb003c3f34451801e2d2a207c00f005e2c9a1fcc00f005e20421dec02f001e2032186c00f005e1fba185c00f005e201a17dc02f0fd90a1e017880880af00bc02b4229805e20120f8c02f100506960178c9e8343003c0178c7c82f734d4617406f862611da036c8ed0cad00e60b48af7159a111432b403795d62bdc5668517088a159201ac3130abd00ce9bd8aa4801f26b4007832913b9003e00789d1006626f449b81a0806700dc4f2817b138a17fc01c817b138a00d42ad88c5113a01b42238032806f01b4223817b138a00d401c800d139214742fa8555006e2312036c9d900da1f3c4f2406d805e05ec4e2800f13a227643e889e100de01b401a8955007217fc2ad88c1189e2f4446e894d1cea33940d289cd007e359c4d8828710060db44838cd10e890696007863b13a105ee00789d102f626a410889b5062226b201bc89d0065003e00789dd065226b2007c1f1045227940d289cd006e00e44d882fb13b20c2c39b89d50cf21f444f089e5001e271433988f316d62f444a7830d137226cc67d8be10be627242328c490f310c3600789c50ce6192c324830d139217e465587b9136a0e3c191c10906010c36021881302a201fc2ed838b240d0c2e3e889e10ce600dc01c867d11e62dac4a78d950f6e1ed4016838f0be617e44e480432ac2255c4ea42fb845227940d289cd006e066c3968c1913c22dac041894f1b2a26e2114c1a5139a00dc01c800d0f961f3c4e489e113b2144490d41a5834a26c40f8c31d135906964d681a5064e26a20d2c9ad001e2714778804d0b5a0c444da41a1935205ee19389ac801f003c4e4851d006e00d401c85f51f7e1572075c02f0b7e37943d0859d0b3e09a425281610df1003e01a8039001a279400789dd0bfe36ea007c673008600344f2800f006e00e42ff80eb118a23246278b6b10da23744a68bfd13aa4b1c4d48c15071e05ec4da89b3038200b431985b911d105ee00689e5006e00d418682fb1362255c01640eb801a27942ff80350072156a007c037006a00e433c88f9107a003c4e4800d13ca17fc2ad400f801e277407589d90d4a26f401c80370cf223e441e906281d700e401b867916d6253c27e851d139200348df89e4801f19cc3c9800f1392147459f8f6a8133190431f84d0812b0b2c8624093879e221c43c83f70dc2121a048c5bb157d023e042808701e6224a035cae70fa22ba2034c78115b9019e454848680a7) (ReplayFast.packedGroup 6 0x8458b83a302fa15f402181b911b22ec41138be282fb00844964119892e1b52010c021001a0d0c52182b30aee15f43388add03de2b3469d88dd1a2e313c0be81191d4913ae23b8f2c86e721d441c8ed50f222d0c479891112060a141e6885b1bb6247c239810c85670acc3cc43438566217401042b394be543c010869d16021a8c57b86a5161e297c1598b0926c2536448988ed1a662d3411086548567008434e86a32c8e4dda061c649127500863e7802080ff00ac2b983430186130418785470c96192403f40c3801a439c0bf4021aa862c3c55d800d00b626642758b0106e607bc56685170042153c57b862d19020acc5db86ed11b6030a2a7c4eb16022aec587800d00b60dcc56683750b522b72010c4eb16022aec587800d00b60dcc566837515ba145c0f787ab0b522aec57b862d088a320415988bb0dda368c818802086e713ac580800d00b6153c01583730ce22b74abc851d1b550dce2758b010a9e00ac55d8b0f0f560dcc21c8a5f038a2a421b9cb0900562c3c006805b13322bdc9b087751226244448c88ed1a6623fc598837317024d0432a83e304b642ec2dc85fd0be61d1c31a8281119917f6ab18faa8a9f153c2fe82b10c92192c06745fd8a9e16a621c93f88a9f160455d8b0f09d62c04006805b15ba418c4628c4f113a23746d0927d1fe913ae2758a5f009a04cca7444eb95762b3400681ef161e18ec57b862d11762d7c860864316110e169318363057324446a340e383061f22069c3850c7a038c712841b0f9e04d415a85f314160c7437589bb05721e744a089451b461fe46828ba30e461f241c7862f079212fc18880d28573106c0718e250f9e0c744dd879b0b7237fc15c8311064e034c34180ff01b64b1c09985810d5611ac2a5438581c638943e7813501c6016c2df838508360ad40718e250f9e00ac3f891991281131e0bb81f2851f0a3c17444bf86b20d84174802d051f0ea460b895f060109ce27a84c681c7038c06983110835038e006803b01c600b43cd87d9051e0e14139800d1a5604ba147c41b001a00ec071802d072e0d842f984bf020e010c97692c70e6e415c4a6894b1a662f4466892ef126a1904aea90cf0fc230bc8dc8f111eda4abc4be809f0c0a0a3a25fc00d0076038c016879b0fb209ce01f89671375038e2f9879b001a1f64289854f01c616a43bf92c704e6006c3a8887a84e7144c00d9067237216dc27584be81c7144c2d4879b001a1f642a7801b04e61e5c3c180e30d321a7c2a3887b1186583229dd1b912b109ce28985a9258e1e6c00687d90076153c3cc827303c219b2139c5f30bfa09cc2d885b71bd216e425b853b07c23ed405b838b071e0bf44dd8691190a2fbc49c45fda0ce054432290ce8b531e6c00687d90076034c2fe92ed007e16a22fec00d0076034c1cc879b0fb2144c2a78385003617cc39b90571296558497786410bfa09ac088863f05be1db22fec0d30b530c244dd454f803617cc400874b0c96018c38182470c921b544438151092626ec00988fb0612034a22ac2e515a9106e1728a50870b2b5c172c5ff0bea00ec006805a848b479420d40ef8f2a24cc598893127de0a1425683f501de22120acc5e51b321774910815904890266202809882e72b745698ad902e6486c3be410d8e4a26ac35e8e9d0eee0b946d7405b80d611545298327146e0e14573805b15c21bac2a79131127e23b4529831d14da2fd40f2810d05d6192c4b7454f94a6016c18e8a6d0b520e5606d9500821b0e14573805b15c21bac5298ae5005604345368d052b1e2442086c38500562b9c02d810d15c10e163e7806a86a705dc47d42f785d20b9c87e8355011e362c0ba801700320332035c06b06a50a562be86490c8651a43258433272604243148085074e0a52035c03b0f260e140358aeb00b62b9c01f8ae305ee2b94b23807715821e4c1c2806b043a00ec03b8ac10f260e140358aeb15ce00fc57182f715ca0e540898a3685ef294c02d8ae10e6e0bdc47a8a84872b016c1c28ae7007e591c4c543858ede1f6403b8ac114a60c9c18e8a3711ae29b203bc3850a4e01dc1ca8aeb0b5200ec02d8ae1042203dc571819b15ce1a94153439580ee0e5404189210b510e5603b8a6d0de60844532407780b62b8401d879315a238941ca8aaf07e201dc03595131efe2b8c3218ae480ef016c57083f10a4e2bac0f78b5900ee153c571803f14d9059668b8c4f02c90e567128ad10076294c02d8ae113020e5457185fd15d61a9c1138ae5063a591c53645fd95c61e4c035872d0fa2294c02d8ae1130217f453680830bd6287c44c45fd8e5a42a43f587ec872b24dc2d44343a176251c1a183db24d50cee85d833b128d05fe2b990bb12c617ba02dc05b155e3bc42d4405b82fe29b402d826b0b51016e1ca803b0f9e2b9c3e58a53056a2bac0f7805b0bf905fe4c6817f15a210e4379c31f146d10e6778804d009e0a9a0bfc17f15821bcc34a84388de72b8c1ca803b0f9e2b9c3e58aeb14a6506c2fec63d15c905fe2a6839500761f2c57587cf15ce26042e6817f190a24fc4a089431a2e368c598831f24ba266c51b8ef1155e2c9469b85fd0fd218ec571902f19b21bcc06143958c76260c573869f0b5226a407b83949353260c573869f08734b1c2d443958f6216a421c8ad1182a25346278e25085e3bc41ca44398872))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34ec85180a3018d022e2e6803b02fa016c2fc91830a2e149c146808b020217342fc8969013a252c4a88b31037102768f687b481170a3401d817d00b617e47b985cd02c225a45378a7105ee2dec04e906903e207743528a6701163d1c01c41dd807617e40ee82490e8200e217bc93f1286345c5988b5d1a76299c9b68a2a82c3173401d817d00b617e48c18160851b173401d817d00b617e48c18f730d3218ec12487b900fa0e3c0b0863b0ce601542e6803b02fa016c2fc85171ee61dbc537828d1a76236c46c8bd111361e92146c5f90a2e28ac739830114d6039c16c8ec6849300ec2fc85cd129625440458bd116622174642926483bb00ec2fc85cd0f6a358c4a8808b06da2cc442e926482fb3dcc293846682c317e428b85cd0a4e0406642836d1272358c5d8885f052601f42ce859f09ae103c416813d13fd03ae4a88b311a6e2ab40508a6680ef00ec02d89a7049217e472d8da680ab149c02a80eb19d601da075c0550c76173401d810112962f443ce85f90a2e21a42ce84a50f4209a42cf816112a22cc44a68d3300aa193c0be81dd004e0f3c02b888d07ee34dc7428afd19e603aa0eec101129a345c4fb417d82022544598894d1a2e252c28b80550b9a14bc2e6803b17a21e742fc851710d2167425287a104d2167c0b086d7004e0f8c0d28bb91056077431f883b013e0ccc09d895b0ba1040601d85f900aa040431d8054827b028c0af813a817f29fc5ae8a8680ab01543cd852705ee01dc021813d017e2a1c1848a6314dd04f6021879b14fe0c245318a66817f173401d805505ee01dc05f8943166224e4439893f1a2e149c289846d005a05f41f88ead2bea381c29785370f1e146c1b0833f067a057c146813d105a103a17bc17d007617342fc87f305ee2d745db8d1711b624fc2d5863285ef32ac53f417d8b9a252c5e880bf0116016a05fc5270f42010c28994cf007e3d32045c5cd0076252c5e881430d661e843ce826912a22cc443485170bf216742cf84a502c202fc8c1808b005902fe55889851a6e1be2045c5270b9a252c5e8858f0f420d644a68d1716ba0db417b8a6680ab00ec2e685270116010c02d85f92306022c7b9876f0076149c021805b0bf2145c22385cd005a02fc49f893912862ec442f8b310f6a1ee4149859d0b3e135c0ca840f107620b4057813b00aa05742a78634817f3dcc9b685270116010c02d803b20720d641a185cd028602fc2fc817d03b245743dc864b071e12441a882471b1641e21a1c08b0076149c021805b0bf204040ecc5cd129a252c4a88d1716622e4c0dcc63303821742080c63d04a502fe4bd8f730d4a03da045c63b0d3a34f4223879b01a61f64339803b0a4e17343c9803f2d165a3408085150a26016c16c84ef20960004321861302861f7c48e808b127e02fc4f18e3682fb0b5401d85cd190a0c7c8d98939206628d20b5c517176e2f444348b250a5e1e843f883e502d608a40d28465114213520b2ca751456299c5348a6f0b762d6c5ae406b91fa219435d86bd059e0086241847d0466204a00ac3a314860594035817d002a00842f98b2d25e905960be801503b203f4a06406b802a0e8c521858300422c5c1a181d902fa00fc53c86730d4a2b340dc8af707f62b744b38aa70a2601ac0f7816487f70e8c5218021162e0d0c0be803f14f2084448b8a9082cb111c16c8165212a0a4c2298c5709ba072a1d1c34302fa00fcb41417d83b22b34010804300d6145c00a83430d4a06e457b8b1703de0fec0be8add05b20e8c8938c1501ce0e3c18084e482fb00542bb817c87472544598894d002a076456681650c66160c08b8a4285b323046278bb7129a1fd429883eb05b105964a6816512a10ace321802a81530fcc2e187f480d3252c434894d1a2e171c298815f0b3d00e603e8293081d00de28b87f5116a2ec42a8885f00fa0a4c82a859f0152067a00ac015006e013401c857b020639cc5908e81060645448c44039807217f40dc81d9159a2aec57b8021162e2b7403481ef16b2190c5804037993600dc0dc803f00422bdc0ec8abb0bfa0acc0354037802a2aec0ec8acd004217f403585170372111457b8b171602089446088db11e6304c56e80372766268c1018679082615bc0f785f3074618ca01bc5fd03b206e40f281ef006d00e600a81d903722bdc01c81e523f20bac05c862d15ba18bc153910a8c5f06e40ec8acd004217f40358517088a2bdc01f9361177918b60dc8b0903b22b3401085fd00d6145c55d8af7162e1c843fd8b01007e4d8201cc1b915ee2aec01085fd16120764035803911de2efc56681ef16b917f652f94e903b2010c01f8021037217f458b42b385662c3a00ac01514bd0ace1598acc802b3c9400a81d90372008458b8a79007e17f6321930a856707bc36082b2802b2a4401081d9008601ac0dc8acd088a005458b45a99c1e091c0a886d511f6124c00941d983b2550a2aec7bb0349153e60183bd2b6507669bb85a9160200842a781b9162e45dc06d8cbf00d625240ec910f06060bfc56e806901ce0e3c28e920b129a313c2ae821d2af116a6963802125f5153e2a792c700422c5c97b81130d4a54ba2a7ca91110647620dcc54f15ba06e455d8021162e4bd431d8b010c7a4e7461f454f86861a7c07b9542868700843ec42b383de0fec69b41b998ee18ec7788b0115ba) (ReplayFast.packedGroup 6 0x22c006805b0a2e05ac3d0893f1a2e05f4049853101724fdc2e687a1127e23b43758d848047009c011853482d705f4045800d00b6145c1ac816b243624fc68b85cd16d105ae049897b1de24fda090c12106a9019e6318974803f024c0be80d3003e00b416a940729d5012e53f8ab3149a459c55a401f8202024c045800d003e01d4312401f803e1e6c0be808b01a60274006805b0b9a149c0258ab31a6e092446e835905d202e4407404b803e0274293879b0116034c006805b0a2e173402582491a6e0dd41b788dd11b625f4699880f00ce270c0b5404b803e024ca9f401f8202022c069809d0126003402d85170b9a007c015804b1de21a8c0c688170a5e0f8c02481711182313c5e888dd0f3a08c421186db021505c629385170b9a1e6c31281b911ba236c699806720c24a4a025c1010056024c04e80d30116003402d85170b9a050c49f89431a2e313c6998b310462012c2c19293209614c431980e7017206d4091404b8b9a050c4a18b31127e313c68b804b0846205c30e81710215007e0be808b01a6003402d85170b9a1acc31e801f02e62da408080d30126022c006805b0b9a22d45db8d170aa2236c49f804b243608c20b9c3310a2e17341ac90cb0f42127449f89391286345c627885f166214c4297859d0b3e108c7a78eed079e21fa00fc17d0c961acc0808075129202e406683cb02021e6c0458331013a034c006805b0a2e173429888b5176e345c2a8885f11b624fc6b3859d0b3e05cc00f8ee110fd06e6318842309ea33c4797418d8202034c2e68bb71a2e236c49f82310c6636f443b417d82fa024c7be417d812645a208bd0630ba22302025c04b15a50276049897b126e022c3e780750b9a190c015863b0286371c6a386eb07a22ac2049c08b022e1f14049809d011605f48898301042a19147d1417d813a024c49b8643005a024c04e821101161f3c03a80d3001a016c28b85cd0056532449f89391286345c59888171a6e2ad436d875c822f024c04e808b022e1d7c28f85d6822f022c9238093013a17343e78075022e25046d186430c7624dc01586131a8d0276049808b013a05f491d874682fb022c049868f013904969278747024a0c0417f86210c2d049628f843d0e6615ba08bd4c90c7a3d3204ec0930116003402d85cd013a40e41ac87cf022e0a3c32194c8822f022c049809d0f9e003402d90390f3619ac90d863b26e102762e680d312862cc4045809d0f9e08c204ec5cd12862cc406984230c6213d4319808b127e024c280800d00b6145c68b852f07c6313c08b8f2f1462104c8f4409385e2022c006805b0a2e173409280d301261f3c04e817d127e250449c89431a2e313c42f8b310a62167c3198423046210c4051818b022e3a940cf8a3b14721bac142417d813a022c3e781250126003402d85cd1e9a40e40ec8359051d027604981250116003402d8527013a44840be903906b20ba486787e10a7505f6327808b0f9e0494069800d00b6173449f89431a2e2cc4118817d03710276327809d0116049404985270b0e111c069800d00b617340c681d9a07253541ac83a91f52305a0c6c5170b9a24fc49c8d17189e217c40b85310a5e16742cf80a309420f3c1fb815f0fde221441d882b058a0b3c5158a6b0c1604ea049c09d0116160c0ee8093001a12fc1b68a668127049404e858303ba2ab4559811501a60bc4045800d00b6145c2e685270f36076481c8d5b127e250449c8d17189e203c42f852f1d4a116c776859d0942063407a819f104a024c14241d983b2022a0eec12501a6022c006805b03ba08d2124c5cd16e234da11ac5cd0f9e40e4987807483bb02742c1812501a6022c006805b0a2e1734293879b06b21f3c03a8d3711ba236c40788690172167c174812b182e533a0ecc7cf00e906e628b85cd2072356c49f89391286345c42f8b31102e14c4297859d0b3e10c42568d3701460f3c0c583f70fde221441588a1077a04f4243872b046a35a204ec09d0116049408080d3001a016c2e6879b06b206e40e994cf26e2305c0958f9710be19ac49c921a83a7003425f41b986b2022c069800d00b6145c2e681b911b605f445a885f0b3e04ac60b8361005906e61ac800d00b62f44434859f0256305c31e94c882fb0d6406985cd046234dc1b68d3b02c2339c05c82e9102a299a04ec1010f36022c09280d3001a016c2e68527207224fc4a18b31046234dc04e892f101e356c05c8d3b036a3c8451841619d6228d204ec5cd024a034c080808b001a016c81c8943166208c4045800d00b604940698517207224e443281610a2e173481c893910be167c057859d12862cc449f8d171282356c40b85310a5e10c4256815d03160f3c04e87e9103220ac45083bd08a204f4243872b0726074a0b0c08b001a016c09280d30a2e04043cd82d50cd656e401683a90602039c28b85cd2072356c49f8939128623b468b8c4f1a66217c59888170a5e3b5c92e904b0b3a167c21884ad079e2b54569818b1f8e1da2092c08b0f9e022c0928161001a173429383652216079425f96470499049629382a701ee15ec0818d070e3204920b0c4390a4e0d94890895482031f3c045c03b02fa016c04582d50bf217340ec87b9052601f408088db0c663ab41e083f92072207404e41018a2e17346ba409d8a2e24fc49c89431a2e217c59885310b3e)) (q (ReplayFast.packedGroup 6 0x2afc28987cf159207bc02d809b92862cc47fa8aab126e525a03bc023002a007c527851300ee0ea40f780d9287a034c289842f003e2b1c02d86db1bea250449c8da310be53642cf8ac50256026c39740d9803e2b1c527851300b61f3c564802b0db637d44a08da32062536455588f1158901de011851300ee00ec00a801f00b607bc59a803b003e2b1c6fc8ac901b215dc6e840d9803e0a9c51981c11ab618cc1b688d914d22ec401f8dd9158901de2898023002a007c01d83ed085e2b1c527805b03de11c418e8a69007e2b145a08dd906ce358c4a68ac306b2313c32082e9291a1f84867895926da46e2011c02307a21f44015808300ee4eec3e58abf0a2638bc3e8803b0c7603643da8ac502f62aaa03bc02307a213d43e8802b0106144c02d85bb02ba1f2c01d8e250f6a04847318077022a14cc58f80a101d60ec4537453382c2528203bc951166216ec01d8e6300ee108c1d88b1f014229ba287c087010a02d20aec3d10a261f2c0ae803a89eb144c21780830fa2016c564855f14ea04d493d416582ca16ec21144ef8fa223645d882b30f69024656c8ad3157e02443668aac87a3190c2898023085e020c02d864b0c921f2c01d8e2510f60f440738fa3071e1d6455f8091023513ae4d38ac887a3144c1e882ff0496086a271d4af1589008e01181898c7619044aa40778a2e17e47318a671fbe28c2011c54d01061f44289805b00ee111c47884ef00561f2c01d85f9031207249dd85bb0242145c3da894d1296345c699883b10d2008c7cb859d015e19d426983d309d5062603b88f109de1f2c2bb85132726451432681890c520f6c59084e3245513be03b857711e2144c325864927260424a34843309de02141d3814b19ed13be3e5862887c31924364814506a901de27282a701061f44289805b00560f843e5803b0bf2517c4a689511a2e2cc403b85bb277501de01d805b0bf201dca0843e18fa200ac041851307c1139632180c287c31f2c01d815d2775030e32580c2837316ec731872d0d122ab20cec60d0071062e21287ee82bb007c00a808300b618ec0ae89370d3a23c4712801f002a1f44015804922da05962dd9095129a254468b8c4f16621fd41f181b882bb149c00f80150c761f44041805b02ba08440b29325031617e40ce805a831741fc51c415d803e00543e8802b01060cc43c9805b0a2e38940728689212a00044a6894b00d2345c6278869085a16ec07587f516ba167c1f58e3d14cd048600f80150fa200ac28b8afd14e22bec2fc85bb1fbe28ec090864f1de210e407587b48243007c00a87d115fa4d7457740f18fa200ac04b87af0dae03c411586bd1f022c12078c121069d02061ed80f080cf025c3e58e250fa21e4c26a945f12a22cc44a78da3129623fc434894d11da188c2f6805b0056020c2dc87ad0bce17940ac864d07be0f842728b75016a132427984f50a1e111c2be8729258e02043bc94a127ca147431a8e9d0b3e019c0c5815c89cb016c09580190b3e023c28e822b15b22b5c5c08ad289bb00b455244d580762c52263c48308fa204a25ccd99062d107639586be877f10741df8638894b0c0c7eb90ce80f707c403d40d58c86191c32280d502123ad41834299801648f414c4491842a25245eb80cc88cf0b7c3338b72888b39cc28f81030c3e15b221ec3a9247a305c0f98300844b08942f883eb0fcd10660c196068127024c24243fb858e1192020c04123890fbe70b924704961d1a0acc5e702b10cb60bb801682bb05743f44317862e0cb21f2c0f30783131c1ab405b80b60f0457443d1869e0d5c1bf81f287830ca452943a387d6003c43243939606003457143438a6605b4063433392722ec43dc918a865b15042a2840110820192110c5dd0c9212e2035c87505a201aa05fc97b2276088405f80db22ee09ac5428a8702261a9412f8a8d05d62a440f2826484434b1c05fc333150e2a0400f8a910fa22a343e58a93017e2a240218a850f4e0fbc196894d149223b469988d30cae088460c40bf9502007c54887cb15260ccc3e88a8d126e29fc2808343150a1e9c1f78631186a02fa1a1ca81003e049c54843339502007c5488ef114fe1f2c31d8a931502007c54887d1151a2a2402187a707de398a192c483021902662bf809885ef101c334428f905a04f20f3c1e715950a36529800d14c109a63ce87a116f609a425786f8849b39cc55f42499de209ac0218ab3158a2b8c00f85bb0bf22c0404187d1153e106457e4235846a2b141478249049a2b8c595838f1b220f0c14685bb0bf239cc0958ad50b3e3c9c632428f846a2b14580801f03f90a361c78beb2875093611a8ac504922b8c2dd85f92b2e2bfc3e88ef115fa503c5594249846a010c0fe423584d607f652b832915fd07660ec81dd958a007c92141d9a5ca09ac99b41b58c82249c0fe871f031d063623e85c30b3905f60df8d5a82d727042a2816b0a8d05ce163813a82e3004c314856923b63e9c2a285470eae2dd20b5c4c10bde05e45b240df91e6252c06f41018036192c3a588e90c92211c2d49206813b121c049c4651149022e3238645019a0c9200fc10101262a6c00f808b02d6040404e80930c7a1aac6c3408b8126546c080802b02d60274049808b001a016c36d8dbd1282368c95f81710e722aca0b8cdbd127e34cc0b590f329f905ae04987b30b9a) (ReplayFast.packedGroup 6 0x36a421a810481c7383c36a80e301f7125c1ec84b70a91038e3e7870e807b192c01e405994ce40c4523403d8c92016401e805b004618f407d86d306aa050c00a80e31c360eb408084968287008c3d6812316ed03ee31e8059007a016c01180fb075a0eac00987cb002a04063e785bf017e04040678c5e8203005405f80b7020219ac088858109a20f8c1848c828203232c15840fb81f6008c38780e305c236640808013035a48544208b392be60d1c36a4101853e2dd45a886d481c7008c3878059007a0e3c00a80e3020215cc1db81708203016c06983330b7e32148ae40e38046033c09180b7031e06b4071838881f7190c01e838f00461c8c367806706aa0eb43b5835900761f4400a805b0b7e357a078c0eb02221604484812281d715cc33740598c92008c325863d0c2202dc0d6805900ce03ac123834720f103ae1aa86d523f6432a033c75b204501663698355219612dc25a8548807b192c00d800d071e008c38783bb204600f42d885b5092a048c321864b0442006c0068023030e087419d403d801a00ec3258221002a16e49038b750c860d6402c87a11c4624e42d38bb10f72034c2b98567043a323a011c023007a003403388e90c86177408087d880cf00f404b8023001a087401e802300ce15cc5e58eab2176151c4b1920701d60f7c34088eb09da24ec0aa8ed9115a4432075c023007a006c84d8fab074a5452033c023007a019c320863b0c7e21ec15f895901d614e40a740eb807a008c320863f02a2025c00685490bb6177c903838b0fb21c6c5dc87c70369019e01e8097002a034c011800d0076006c03386470c8a0544075838f074a004c7e785b91dfa050a075d5290789019e01e8097002a008c00d887b00ce0e3c17f81e10c9a46e496388c302a9019e01e8097002a003428280d30c26008c01d8bef17b2239c49c83590caa194c0a181e507c616e4173854924fe391c517405d878a07cc02f8177047d00f601e87cb00ba019c01e83a9031e03ac0c282ff060207cc1ab829d0436190c1e240eb8752385c60b817903e60c1c14e821b0c860942071c1850719017601e83a905fe0174180406780ce192c011803d00ce19243e583a90246190c31e9647138205ac4a385490afa0234873821b1c3622c2033c03d0752008c03380eb01c604241ed90ba81c7038ca56906707b649fa071c3571f6a0f146d280e281d7286c01e4067807a1f3c1d4864700ce0c1c0708deb19ee05dc2c5801680cf00f41d4911300bb077c1e08dea807b00f400a80f10046019c322805d010603ec3e88643005600ec09180eb063e4e62091c581028d03ee01e80150046179c2dc80fb1c4a1f4402e80670c8600ac07886450106016c01d916d0a3a42544a588690b3e04ac28781c302b23e8c06785810245056601e801501060d9207dc02301e2019c32286430ae604245c5856b228a3c62075ca290abe28f44e78a38810320ac0d24067807a0054078805d00ce008c04187d10d5603aa033c02301061f442be82010972017c0ac864d01021ca407d806682b30df4384824704fe1c4415e405d804624d4078863b12aa00f400a863b0fa218f4015808300b600ec712945f129e368c08e851d00b904765288aad20622b62078c64101e1017600a87d100564d243e8803b28be2534699894f1b464b7c02e831d13cd03c6323803d002a020c01d805b0c9617e40788aef14ae00543e88afd0056273c57d40f183c200f400a80830076016c3e8815901e2192c0ae894b17fe253c6d188ff10d207240118527023a291c52d8a5512ca1cb47e38a590db2434c267841d0d0e0c947bf40f1929e368c4a588ff0c9603c20aec37f069207cc18341598c96517a08ec64b007a005404187d10076078c1ab838f063a2df2078c02302b21f443d78dc101e1036600a87d1007600aca2f92d525b227ec4a788811b464af201ec79b0fb2057401d80d900b6008c178803d11ca17e402d803b0c2649444a588db0b7e1ed48ef811d00b616fc01d889b1272250c5d88b311bae34ec51d403d82ba03643cd80230c920d9c325817f1c3600f42008f69097622e43118443052a0d3c1a8824b295a410214ac3a7074a0a5201ec17f00460d9c3cd864b0c9203641bc803d09a215040b5830f097a12dc1d383a50c46110c14a403d8f360d9c1bc817f1c36008c325864901b215cc2c08623088600f42a48e47138223ec1aa83a700261b4c3678296807b008c2c085730c9212f425b90cf20ce00f447d82958e9613cc009417f80461e6c32586490076036402d817f01a60a544b58581221215242dc85ef02f2061405b835101ce0e3c12687b886f30874011429580461e6c324815d043a102a0bfc0230c9203643cd8295117205fa1b3c15d01b2591a14bc50709e5057631e879b0fb2008c34f8bcb0076016c2fc85bf00461a7c96380d902ba190486780e71246419c174837921961c6c2038549097a09343da87b90e460e3c3c688a7052e0f12126c94d12a2313c598904b08450576011869f01d5048649f8943189e2cc482a842281b303640118f730d3203ae963836481b31e6c53140778f9e1352011c023002a007c52794ed0046036403b87d9007e34aa06cc023002a007c1d480d90a9a0934a4b40d98a26008c00a81ef01d601dc1d4864b011a0364a8b40eb803e32143d084bf14d103660118015003e))) (q (q (ReplayFast.packedGroup 6 0x2534699801f00b2015401e8b2f003604442898ac112f22b1c5628abf0f3a1e7c8708ddb09b217241b782cd098d044601e802300b22dbc091894b17a22cbc00d894d1a66044401192b9017d044602c802300aa02fc135893525260c4c7bb8c2f1475006e00f87b100aa016401e80231682477c8d682df04d6494402d801b0c82044431f876c824701640118055007a034c129411995e209ac51e405580b200f4011805502321f3c01d8b6f007a04643e7803b00b2048ca72814b8046050e18880be8247050c08c87d1002a048c01e80550c26016401187cf007602fc1cc88f5262621bc3db84d912ca16e44a6894b094642ec18488ed17a223fc1f1879f20d21af432c816f039a200a0a1c1190fa20054091803d00aa184c02c80230f9e00ec6c889710f6d048e01e81190fa2005400f805900461f3ca93803a82330464071c0e30029046601e805500b2008c05f814b001a016c08c8af115e629540a18aee823300f402c80550246184c1c3891111e6052c006805b0f3615cc0158023017e379449f88ed0ca60f8c85d8547031e0c240a788cb109637b400682ab03c604620a7c6131a8e43442259318829700f402a86130246016401180bf0076104445e4123807a00ac02a8059004602fc0a5801f024600520a5cac9158a293c34b939e82471f2c289805b0a2e020c01180bf00763df42fc891682330d5c2c590aa8217020c00a405598ee0464085851300b200f401181230fa21f3c00a803b00aa2cd45638ac5217e48b2091c51300b6016401e8023017e00ac0a380831efa2cf416081231592296c28b8bc682473df416081230a2e2db42dd8c22828f005400f9496828737d4637938c82431f443c4411982320482091cac5149e07145554121802a3bc400f80230216016456290bf149e2aac02c801f158a00f45638513004602fc48587cf00762cd491641198af6042c3e886410c7e47143c492b0821718fc320810b12b215cc2a3865f1795042e2b98059171615ac27689350881016601180bf00b24b2a075c6d914b101660418a63004601644418083002a003402d87cf023203ac2df803d0056008c069862502421b6c0858ad68243189492882b88233020c3e7803d0056003402d80150046016444180bf0c7611d430992511182244407c8d050c4903e651480f914a103ae31d867b0ae603ac2a3840b07ae064a080c631063618ca02cc101003e00543e58101003e00543e88023017e00ec01e802b0106144c1cc87b7129a253c68b8da309d60c24523805907622df2080c51300b600f401180bf020200543e88083023200ec655894f1b462b240158a4f27760ec44b94119820204163e58014820300f4563851300b604043e7802b15921b6c6fa89411b46341452741018f3600f4563851300b6008c05f803b03de2cd46558df912962b245e8803f190a29a201ec03d01e3038c00a801f0046198405f40e381060256011806fa59602fa033c7cb09a901461e784a110fd00f603380510e4600f432580e30c9205140a8814b0d9e1d6c1a7806f0b720d6401d8e25012a17946b18014812b48842f7406f80a2192c071864902961d6c3a586430c7a008c05f8123012a020c03740958c96192409180e3016615142be806702a201440a5875b1c4a15241f1803b0046190c3a58723017e0d6c104894d012a4d8c6048a511b422932071c051007a2fb2033c051007a192c0338649028a2fb2033c64b00a200f4033806501d62fb432480b280cf192c01e824700ce038c4a34067807a38341be824700c6192c08085ee80a300f43258067048e192431e811906a203c4028889f0a820c5c8738e1b007a192c321802301e219240918067048e014418b833b088615144ac88410c7a150487384bb02321b4c082824b0f96188c0e384f30366004a028c64b0c9203c4091811900ce008c32186d3020a016c05f85730afa01443e880830f9600ec4ae871726c63df44a68951058220ec598851d0ec5014601e864b0c9204640288143016d01462b9801501a600f43258067020a016c011864901e2048c12380e7022206bc3e4803b004602fc0288543049a315a078c03d02320d441ac864b0c92019c082805b0496091c2dc81851b32019400a80f10026051c05b80eb01ce466c0f580d30f9200ec09087a0828f019c01e82471b320464324814281e300f43258067048e366408c8351030a01943248023010e03c40a1c611081103c607880b68233019c011864b0c8618f4324810500b6091c05f814501660d2c032907901d6050c6cc84c1002a034c2a3857d0b0204620a1c64b0c86008c32480b300ce091c0a2806501d618f41a590790d92041402d80bf024615143d7857d002a034c08cd68b1efa1474285835c820b092c123801b1002481c00984e90e29019e01e864b00ce0406324815106ad019e01e864b00ce038e32480b306ad019e0718067098a12dc36a4067807a038c6f9806681c715142a4857d0c7a44f2033c03d00ca18f491985ef020100f6011803d069a06a4324864b02a202cc0a2863d00ce040407187cb16721794387811881c700f41a6864b0c9202cc31e80230352019c080814502a2038c2f7848b23f61b52080c5450a9215f489e40e3804600f41a686490c96054405981450352019c07180150c8618f41a480bf109600ec07d86d50dae47ec032827b05da) (ReplayFast.packedGroup 6 0x25aa075c03d0056163c01a801b007617e42f5894d1a6619dc33a820308260c0c17f934f035a18a47d5810f01d504163e8802b1a7102b600f801b005a2f844a18b311466070406986328107034cb2e85bf11aa02b40e0855e807b00d401e8d2b12f5013600a805b006a034c97289511662253462785bf08461474831965b13dd00f601e808302661f2c02680ff81b616049638133003611ac7e282eb23ea152a041c03d006a020c77887cb002a007c9fe4083807a1f2c04140ed958a38bc4244083803600b4006805b006a00540f7801f158a2aac5f0893f189e418c0418abe807b18f401e409180b610bc01d85f9003601d42f58091129a313ca4696190b762c7c463403d806a591c01e801b005a00ec01a80ed002a034c4cb894b17a21f649b68113008607bc5f040ed803602fc01a803d005a00ec46b8043085e3894116403d803600b401d8035124203b43ec80bf00ea235c021805b0bf2041c1da8ac4806b00f43e882b30c7600d2072c84f0b7a168201ac035007a1f443f24035806a00f400d802d01fe039449b82110f9602fc01d8b33129e25446d18b311a8e190c082410b9556087c52741078a2e08b2082c0970d2e1abc02d85bb078d039601a803d0fa211d432180e48137026c48a810081cb025c02d801b005a1f2c072803a81ff190c00d802d007a1f2c01d80350fa203fc23a809700b603962fc809b121e2ec463d409b9a8e1abc280877927ca1b64a5d4035807a1e4c01a8066807f1af440386ba806b00d452892270f6200d401e87d1003600b401f890f1762026c31e80970056389463d409b806a00f449b80ff157e1f4432180e4807f1f4449b82b3023900f601a8015003e00f455f80ff245100f601e803f0d2a013404d85ad14c62a2c092409b807a013400a801f12f604cca6d403f9b0e03dc01f8bcb024a1f6201ec9370506005400f8035127a2afa01ac01b005a03c4082805b006a00540f7801f007e2b2404d8be0806b153407881070fa200d434a87990b0e1f2c01e40358a9a03c408387d1020a016c172810b159200d42dd80bf04621d0c46e8d1704f9042e0788107292e042c0838049020a016c083879300ce1a743e882e50a9a13bc1598164821715340788107020a016c17294970b76040446e8d1725524dac38383f10919041e078854d020a10bc172801b005a1f2c01d8107045a02fa083c7cb0fa2190c01d89370036041402d802b0d12039c1818301042a085c1dc804d0346047c32280cc820b00340938a6281ff03fc44140f18c762a2a076c7d100ee15dc49640eb9292248c86740df8036115a04ac07706ca10e45ee82a680ff01dc3f2804d0b5a025400d802d00fe293451485010382037c01d872d1b2a254459886370be60c1402181071795037e02685ad00ee1f2c0a3857317962844355407f809a16b404a8077003600b43c983271462037c26a80eb0f9600540a38bcb01da45cc03f40ed8f26006c01680df09aa003402d82b5205e2f3c48840eb803600b41b0810481bf1cb410f4095a66e025402685ad25c902560a18a5680ef1f4400a808300ee1a7c5e54083803e293c18880bf054e58ba03bc7d1002a007c0268077149e0c741888a69017e16b4b1740778fa20134041827725ca1f44026808304ee1f3c01d8077012a037c69594ba812b013413b80151a56184c1c3936a80ef1f3c03b40838036183c0164077803600b44bd8113025d0166188807700b2294203bc311149a1f2c3e7800d00b600542df80150056006c0168a5914b6140436d824480b318f43e786ab179501562af801b005a0d8c92891b70db6046201ec57d0761008e0ed84fa803703c402a8059007a008c3c980830036460403b401b80aa020c3e8801501a600f400d864f0c26016401180bf012a1f3c01d8c5b0e9a350c4a6857d0b7223b47cd409581061f4400a803d00360254075800d00b603b4460906281db193c309925081d7025420f8447007a016402a8023017e00ec1cc8c5b1e222534699867e810700f401580950036193c0118055017e03b49b080970106016c8b691d30a3a0b045e380eb14b503b602c803d005602540118055017e042c56c813514b6157caa78d3901da003402d884d11f1042e04a8527007a006c0118055017e4e7c20d8a5114b22594653810b002a066c146851d243649443ef85bf06e6250449c89110902120c03c82cb12060a1442f8a230219042e01e801b012a015401180bf273e2944653896514b2149c04b808300b6291c28e82c106e5025600d8059007a2bec04a802b15fa1b64088839314ae4c6494c891114e24944085411180b2006c01e8afb012a2bf401180bf0732540c52b4095807a016457d801b0fa200543708055004602fc22a87cf00760e646588bd90626016c1b68a3b22ee29c200dc0590f26006c26a80950f26006c26a87cf0f26006c26a800d00b6015402c803d004600ac3e5801502222b5c56c86db24a223cc94941118f26006c26a800d00b61f2c00a811100aa034c01180bf0b7e18042af88d5029620d2088c03d004602fc578861315e64944479938d14a9038e00f8104812b0764577401b81c602540118123129a313c00d8111007a184c135897a822300f4309801f004602fc1cc87b100aa0164289842f07da523401e80591682144c02a80231de2122200dc023017e0e64091894b17a2)) (q (ReplayFast.packedGroup 6 0x1f34707803b0c96192404386c7001a1e14041861f0f9213cc66b84330212198c2b48091016e05dc0bc854903de163491e804b064200aa048c0011082032c2c64087a346050405b80cb01a20d92041c0010f0e1b24324864b0e06383c3e6863d0e92004c041932100022c4c1d78109055232ec04390828107004c324864b0076383c04183af0645021e06882ed02ee02da041c0010dae19243258083154a2a3ca78912b06260344095871d1481020e006805b0dae327201dc0830dae1f34006805b0076327498f403b81061b5c006805b193a1f34380803b1c1d020e70787010e92020c000800d00b6147456d8087012200048659492810700043e68b13001a1b5c71087011c1e1d248b78083010e2a3c1608a772196024632583e0810f491c1f783530e8d020e00087cd162618f436b800d1c4245bc02d8de51272217c428859f015e01744a18b31127e23b457a83311c1e056c359800115b62144028865280f30fc46ce407780f618c203ac6f5025101be1778a9080cf09a4954405d8002003402d8adb0a3a21445898e210b39013e0009486809700043a4800d00b61f345898e210096491c7418aa515960d843d08517127e345c297863d014d012e3e28e7280870ea40068043009e0f74025404f94360ea4006805d0752003404483e5053a444a025c34f065a0d5a024c2c7098d010e1d4800d010e021450d81a707ca078c05a403d80021f7201dc0011626420c8658c1702ea0ba201ac30d121900c60008995154a2c1c09c8131098d00b61bb824106a900ae1d4801faa7a29e200ec37b01b9006e00087da802b36b4000c00100de000400d802d025e038c00e8001002a007c562821106c9007e00a801d006a007c01592c7087200ec355402b800244ba00fc01d042200f200ac01f00020124339802b00360054a678035003a15cc9a5800d00b616fc5d3893f1a6600c4465851f00764dac993807907c6258c2a389871f2a104c127403b803a4b1c0278461172900c600e8001012900ae00e800108720d9200fc00129dd0076000802b29de00ac00e8001003600b400f81dd025d007e00f80012d15007e00f801500560074021805b006a00f403a801b005a020c3c982e500ce0dd42dd89b3163e028200ec02b00962afc172801d006a00c404180770106006c016896700750076048805b001a0072048c083005624dc04885bb252102460158937292e24dc01580ad002a163c217801b005a020c16180010f9600ec712811b072e4382041c02b000229a4025c01f009501fe20f851d0ca101de00d802d001a016c3e58f43002900ae000802b007a4b1c00e800d00b61f2c99b801501a6000401a80752d1616fc00d802d17c224e442f893f0a3a2354789859f0b3a04e4b3385bf0002291c53386a314de320c13284a1079e196a02ac7c101c9012e00a80498f960072015c01d005624dc01ec00106c900ae01e86950c861f2c01a802b003600b40068001002a19ac9b08384807b4b1c3e58643006a00ac006805b0002006c01680150cd6034c2df809b0202193c46d805506c62de201ac7cf003b037c000c01b005a00d402480010fa24db400a807f003e010c0f78ac515562f8402d893f189e418c03b8abe80030124000801d04be03fa00ec049006a0004778803d00ea006c016804300b6007400f8517002a1f2c01d85f9045a02fc49080d928be080c4a6830305fe313c073838f1d8e1b2a00ec0350086016c02480011de200f40158075003600b400e8697149e1f2c01d85f91f59000601e802b009201d401a801b005a01fc021805b000216ec0f787cb021600ea000c03500fe010c02d803d0056012403a801b005a1e4c02580f701da10bc00f80150f9600ec0488e250f6a08d41cb843f0372193c731894d129613fc0008aad1a2e21d428687f5059e0b440c5404b80fe00f401a801b0096005400f801c809700d4355807f0086016c01e804900ea045400d802d0f26020c5598aab156a2c6402582a702c20b94033967501ce06e2041c0350d5601fc021805b009201d404187cb132600ea041c049006a0774124803a80ff1ff402440598d5e2ada026c00d00b5012602c87cf006a00f40248097002a016403b803b12f6006c069937d1296253469994bb25ca1cdc02680430cee563c101850506060bfc3bd82df0162419c9a782e903d647d49b784990b65016604b87d9006a4b9404b8015001a016c01a801b003e00f4024801d00b2012401a808300fe48a2041c097002a01242a6808280b30054006805b0b7e02fc02c82e5208a2354ad5409792f600d4972803d012e016c3e5803b0bf2012401a87d10056006c01689b3129a253c6278d331b4601fc4f3811d20c6596a024c049126a04840a34049806a012451d803508b1012601a803d003600b4083805b01d6149c00f85bb0a2e00543e8802b009212942b181c91fae0bfc336838f035a1f2c69e83b900760a042fc85eb1ac225344a582d11a9223b44348c631f2e167409b83d309a6210a024c10700b603ac28b803d017e006c01682c90f2220f441c8b6b10ca239c41d8913003e00543e8802b00920414a8d950927ee3b5407c86d90eea194c20985771b99041e01e8035001a010c04b821c81d700f400d858f12f6525c2be87990d4a03ac3e5801526c216fc0e987a3127e23b49b586550ca607941f182e726de) (ReplayFast.packedGroup 6 0x39ca02cc6d700be064c3a3804d0f92147c0cd8103221e3a0c2b68203031a01643ca892b12622edc5b588d1085a2bc45a68aee83371b5c02f819a834716e43d6969a83374ec40c9405f8e8e01340cd86490c96184408480b709f215bc0d4851f07521f0c273815700be1d9a0cdc19b0eb61f0c296419b8e8e1f2428f864b0c9204242b7856908661cd404f4199803e1f341c841858c8606143e6819908de190c0c2819b2a6606620cdc6d902ca190c0c281990c760cac0458a3883331f3406880bf0db2065e31d80748327034405f86d900e9064656b86d915a5063e2fa89bf1c5641847fa8c65225a3d140dd8170831b1a5c564418b986a34ea0c2c6430c760e420bfc0d10db602fa0bac6131fed05c6266851d0856225441480f51dc2167a0b7c8ff10d21e3c36183390b4505ae2148891112a11dc105830c80d724ac035892882cb38a404441618c72343c2e087e8811718ec045415da21e0a8c73941258c12049201dc78f007502b62e980ac80c7018c32e40178b1e005a00cc58f0031056e2c785e882b3163c24d41578b1e055a02dc5b500b505562d7805a82a316c402d414f82a2016a0a5c5e300b505260a4805a828f177402d41438bc2016a0a0c61900b504ce249805a8253185402d4127891e016a01bc609006d049628e82d88247001c26d41218af21ffa034c51700d10036006843c823f129c451411d8a2e063208dc3cd0c5503a660280e8804f009c402411980c60e2a089c5e51f4104460c880d8821f16dc02d410d8c7e1904084400180023baa085c00103cd041e0008850820b00043454033800200ca080c0010f1500be000802e81ff00040cc40fb800248ba07cc0012b8103de000948481db000475140eb8002473a071c0012779037e0008ee681bb000452e40d980022652069c0010b1103460008b068197000454740bf80022c32059c0010fad02c60008b12814f000455c40a180022b6a04fc0010b1902460008aca8113000453b40838002290203bc00115fd01d60008af480db000400f87d680cf340414983bc80a314542e687a11ab624fc49c81c10376345c6278bb1140e14c42ab8eed18ae00ae149819e803f1dbc3a4863d0f9a00ac3218083003e00043d884df001a07bc02d86b300a226545898af515fe2b6c42886491596297405380ad16b20c7405081a50452501c41588a1103a192c04f8067116a2edc5c7855111b62e7c03b406780022b2c42881bd2552031c1f58d3b1e4e25fa028c00d00b61ec4a6b879512562ffc6228bd1176e07bc359805100ce2b0a028c1ef17aa0dbc1b883590f2a24ac5ff8c4500ea2f445f0879d10d2137c37a81a5200220ac01d847b0daa192c32490fd05da0334044403b8b3a168c0cb9192803f192400080830c861f3431e800d00da00ec5898a5d1c420c4400f8a8f0c9602341d495168077003402d86b30f2a24ac4998bff10d200ec5988c450662192c04f809100ea2bdc56e867123f218cc28e859d0b3e195c0df805080eb24ac5e88de50f4232149b8807514d50246a6b800d0b7e016a036c63d0f9a190c041802b0e921dbc0364089a7d602241958a34811314742fa832b12c228e43ca80a7125604a4928406d8002003402d80890a4e02445898af515b6214452e8e2100022654036864b013d01b628e80a7014202b40d2882b00da109483088c1189e2f4443488dd17c2167c4cd813a80db08a4444851d0cb611941028b3707ea01b432b90e50c0d02b61b8817c814f1bd492887df11b6127c318406d8cb608a403d88890c620fd403688dc81433f245918f06812f38ac28e80ab1dc21e4442d859e8123003402d80910b7e535a048d4d7001a2f541ac93b101b60b9c87e86d50c9603ec0ff848b031e1524af0840a811300040fe408380561f3431e8749001a020c044864b0122025c125834f0daa192424b902100c6386c05981ff05d5025e00080910e921f343e485f3012a025c73993b116262a948888a40803f000404d801f14ed026e0008f08812f0004006805b0f9a025c2df9308812f00043e6800d03de16e4041802b0c96190c31e8649113e18442b885490d5a099a04acb1d009d02460008083011200ac3a4864b0c861f3431e800d07560a6c9eb8649092e4dbc259878d0f8a1ab4a6291c512b20ba41b240838002190c31e87490e8e1f240418091002606b404a94c50d5902563a487470f92020c0488013035a00ac0068095237a018c25982ba812b1d243e4884b0c8600ac36a91c711d609b422e878c81230004321802b0c7a1d2421984e709c21ab436a878d04da2322041c7490e8e18f4041864b248e15bc3248959129253c2041c7490e8e1f242728082804b000401240838ea60eca040c081027500ee9bb8bd1001a00ec02d406f800200345898aa51c4201743a78be08077533c5d3402b8c8600ec36b87cd001a016c015806f01064fac64e808380022c4c5528e2114822144888406f8002003402d863d0f9a1b5c01d802b00de0bc47078115010626545898aa515fe388456d88511bca0d8428e92511ab624fc49c883b0be223040dd82d11c0a38ac043c0f5084a13f44134083993a056c5538af715ba19c43ca93ef0a3a24a44998d092002154459882d11e8a12b432d8a5e80df020c64e8aa715ba1474037408380022c4c7108adb006614748b7404b80025742015c0010e92)))) (q (q (q (ReplayFast.packedGroup 6 0x344372864f01f6069c02481050022000c0d0808902e60cc406e817b035f0c9c04141a9828204a400941938a2e16ec3828d3a830f085c17e8cc9020105ee739815d221e040c664849082e713540508515072e20ec988412d81ba3f7475d80a68007135406586e50dc61b5c096823b045a000c1cf80d90a2e263c4a5895110ce2cc419e834506b21ebc2dc86f10c6504b6065839f02e61cf439f86b7045a036428d85190ab611940d2812d06be4ada0b9c0d91ac21efc2ad8951034a2cc4851401181a21b6437186e5034e012408284d501b201dc00080110196274c1cf894d1296254c6b08d3310ce1fe4a7882d511ea05ec0b985650ab621840d2835f037e06d419e4173847605ca0bdcddb0fc505ce10681d68023193c07d80d10dca069c26a80490dae1b8c082800100ee135406c8e551bae146c28c894d129625446278867166205cc1cb80831a763ec42dc81a50f5e00442284105820a05de26a8001059e0cc401982d10f1e36544a68d17189e34cc0bb85f3020e1814301817b00aa3a04739856f0af24d3c475417b810605ec0c0c5cf0c3505ee03b80d90fee56a406e417789aa000403b802502e7135402a889882270364050850d21461094409405581ce040c02a410585860224045802481c717cc08380818c8e191404581090201015676380a08093193c07d8091034e064c36b8049028e1ebc02a80e3020a15242a2808102aa016c0d5817727e5041626a84dd072e034403b90571296219c0008113020a15040b981510be605ec2ba8561113225ea0bdc4d501420394053857f004905ce0c084dd06b204ac961915f1b8a06a418080ca81c7135426e8397028e1ebc1ac864f0192060408981050a8205ec0a8812b2586457c0d48187014230544a5886701c6036c0b941878aea15bc723843b08f105ee274817b030e004c2ba856112f6085c181417b89ba06bc0d8817301b604ba0b9c30112f5044e0aa945300b5041674c88e12a3a0542064c4d5028e1ebc1ac85490a8a020406440cf864e0372064c14700b604ac08284dd072e1ee44a5886701e2038a040ce99096a3da4a3a81512b6a118c0bb8b4880ab051c3d784d50c9e43ec91080550106020405080c9014e039406785491ed20ff402d8647029d033e3238645019d03960688077000205ec11340c98afe2fea040c1470c9e15d40898f390a823da41fe8155019e04a43238c33172a53c2039c0d10142089c03b86470c8a053c1e2818302a101c606a864724de1914094814f0169015618f80888093193c07d809101a2069c26a86e50dc61b5c2fc8055036601cc1cd87bd12a22cc402484dd012234ec04181ad06f63f12024c4d50bf20e6c3de894b11fe21a44a684dd01a203642dc85c121f60bec114808910621704038859313c6012441d407180e21b1411b86b101ca05cc41d40738366193c07d809100aa13740d384d50bf2034437286e301b21b5c0dc84810f6a25344a5886b11fe1b1403985b90b821ebc87d82fb050e0d64044881f10b208f400182c5039a0324171407381a217e43da894b10d2120403984dd01b216742d081c30a4a06fc04041c381a212042fc87b5248a252c27b886911fe029c2ce85a10d8a1474095822b0142044c9108354837306cc0dc8090837b06fc0dd88108373193c07d805509ba069c26a85f901a21b9406c86d7038630440f641b38c9e03ec048805509ba069c26a85f901a21b9437186d70d6a06cc0dc81bd0b42070e2dc90fb035906f62fc8869272106e635a84d50e7e1cf42fc80d9073a1eec0d285c10b4221a446d81ec836703440d384d50e7e1cf432780fb0122015426e86e5025606cc1c78beb035906ce26a85f901b21b5c3dc8951166206b487d85b903d906b604481a1863a037202ac1a709aa06b40d384d5072e0cc42fc864f01f6034437286e301b21b5c43388690372015435c81c3038a16e42cb87af06b20d0202ac1a709aa0e5c2fc80d901a21b8c37281b90f7a253447f886910ce0cc432780fb03261b5c36281bd047208ec2dc85c100aa03943d781f1079604dc19c8335081e06840d984c90016029c0ac86a0837321a443385f90e7a1cfc35b86b5037217040f8840f026e16943c78344838b167c0188d6083871e3c2cd8344837b1b142ce823b0a4601520dcc73d0e7e1ad42d08137026220420dac3c904720ada0d9c6e30dca08a40f8833d067e1ae411c823b026e1f04358840f07ce10541ea41a189aa13741cb86e50dc6036404482c3034206cc433833d1a4e1adc2ca8d60836713540d684dc83430e5c0d081ad929633ea0d0c2c310ce21a419e8d27034208ec29187c0834f193c0c987cd01f500c626e82cf0061066e4348191090616720ccc42507d611320c8c86910ea3e5c16787c0831b24ac4948bb70aa2339c2ab80b901ce0bac9dc830280bf061402c805f0322064c3ca804d125624c44948b6b0aa2412c0738c6706060c04101851f075213240c682a12b1106362a89061209621a42fa851d0db21bbc376887515f62a8405584250be23c4c4d0805480bf064c02c8185009a2c144c88ad9026a2bf4579851d0dc61b943ca892b126224a44348b6b0aa24184825842501ce0c0c1808203075219dc55186b50be2015202cc1850332017c02c40278176009a02fc0c3032605749d84059833206140b286d700be064c02c93b10f86) (ReplayFast.packedGroup 6 0x8a007c00f004900c602681c1016216fc3008d5b01960d84028400f800601d406880d9001e02440188049009a021408380410162010c37485bf09ba01bc16882cf06c205f4263404180820ea431d863f0c823e8c183821b054a1062042c1fb01120b0c028c04309b90126018800300ea003c0488051009201ce2ba81032561014600780910006026403a40498142045401882f1001e024426a80df0f1e000c03a80d1014e48fc062404189ba0b0c044803b85ee0a62018c00f0122000c03a80d1019600cc16082cb059a022400e80b10dd21b9c04c80b3014e02c406c804d0062028408380ad0452131c232804900b900c606d84672051005674085690a120102007c00300ea034406c86d7001e005426a8031016200ec2dc84b10b76173c3d7863b003601dc000876f00ae01441c7839701d613740818641060e18fc10d829d029e0d5a028c25d06b2415c4a5886711fe1b1423d805b02560d0426e837b069239cca78403b800600c4058801509aa003c03a80d10076014445a8bb120ae0312028c63b0f1e14c416b80890c825a6c1bd8735006500ee1c78e7301d500c600a802b8f3602ca00ac00f000601d40158003002a00c4044804d022a036406885d111e6236c293879b02b605fc2dd800f0f1e01d436b83310086032c16582cd007640dc29780b907c6190431f91c5016e051406580dd0c7601dc02887c50ade104c66740518c8218fc8e2804d13ae019402885f30c3e18c40ac827280a31f242b781210eaa23aa01dc6e9116a345c42f893f16f621b4263882b007500c63c795b90582137402180ca802b003c00180750162005404482c30582137406583a91ce5005600a802b8e1a00ca00ac37b001a013a007c1150f1e000c03a80a1020e01440588015005613540078c4f0aae039c320803105e6032a018c185219d003e02685bb011204543c780d101b2233c46e859f0b3a428c30e80af0d6a1ae42418481001e137401882c9059e0cdc0c28263005e11dc03b883310e2081c197400f815e0364198837b02760034417800f019500ae08a8051002a022400180a100ea00ac4a68c5b133a032a015c7b10162041c05081150f1e1b5c62785570156021487d80730b7241c446c90330055021603a899d006501ce6278553099a345c87d85b9003614bc3ea876f1e8a047a00ac0030162041c050878f00ea034406c90a9002a22ac04280bf0f9a13540478073019a253468b8c4f0aa613342818449055d03363da863b000101ce16082c7058613743e684d50056041c050912d0c6206dc2dc80cd189e253460a838f00e5033616382c505821e3c06c85530aae03d44128477084a031631d8076805702843c788dd11b2313c5d88a0708a600aa047c4ab096212bcaa49070810b1b7c36e81a4802b0b0408380a121520b1c16280b10f1e000c06880d908a200541b482630dbe02fc04287cd09a90216033887d010a0e740dd83c8810b208c07a87bb20b1019e5d88a0700cd005616382c5020e028406c8085009a135400a8057095612c41f48c3520e1015e02b89050df502163c785bb098e16744678d17189e3d142974051820e028406880d90db61ba437380ad10da015c17d82291166207c04784dd010a0b041b680cb00a2010c26a40858b9a02b408a80d9010a032c166800f018e339c6268bb7082e108446d95c2810b023c26e85cd01a2010c26a808519ca1cf4033408f8586501a015c78f0142041c0158556810b1e3c4a6894b1a2e2f446ba85310f420b6c044404992ee3d4200cc78f0bf226943da40178c7e053a001c1a10112000c26e864f01f61b5c87d85b906f6034437186e5034e012408080c50a4e135417382e9029a02140118d8b011e04fc03281430032005c066402386aa2dd4011413f81960b3416582e905ce135406c826f03ee224c0668281079611dcb5380e39a022fdc207408f86f616e4293969b116a2ec482b87b901c601da042c0850046023a062c4dd09aa193c068838f018a022408cc37b2b3903163c780d9058a0b1c1ce839b023206f41de830b081e0694418855524ba03141b58bb71a2e202c46d813f0bf2428a08cc73d0c061ed44a6894b1a2e23fc92e8287034a2164228823d08fe1b12080c64f01f6000c26e80490a4e069c080817b0a2a028408c838f01d639cc041831f0112435487e910a823301240bd85190a3603440d384d50006040403b800102321b9406c9057129a252c69988ff01ba3db433b867508ca215c4528fb30d8a134c652417b834e135408080770006012406886e51076253482b84d501a201dc0008e550c06181443a88f31076240408c839b081e21540b9823d03a233320b9c40f10f21b1465283d319e504662fc85171ca90406001804901a2069c08085171f1216ec28b84d50bf21b9437180d90a6220ec4678f9702be0bec41885171076233c4a6859d1f2e1ad4051813b032a1efa080c04901a2069c26a86e50dc6036408080a1020e145441d88dd129a344c851855d0f69040632780fb0006137402485270dae06b4016d0fb0c8e052c0a1864500ca053c08c802d019a214c0d48100820b0c7c0414003809203440d386e50dc6000c0d684d50c0618142fc810501a203641cb817300ee000482b894d129620ec753886711fe146c0bd8239047600ba0bdc33d194a0d7c48341738a4e004607180948007)) (q (ReplayFast.packedGroup 6 0x7040cf40d792662cc48518929176224ac5ff82f11bae1ee43da8d0113120e3c3dd80d701f604ec53840d797621ed439e8dd71312340414990a30aa22edc5ff8ad509c614540a84047958e52fc56240218f2a00ec0108929176226cc3dc8145153900863ca803b028e011c4948bb11366008401d800b0f720e3c09f80d7029104fe04080d7a4de06a2010c03b125219cc00d876f00422b5c5d887b5052634040b38034804324ac5db89331662428c4948bb113662ffc00587b90f6a34041c787bb1c5204fc08c8a4b15324c6c71a8021124a0692023c79512662cc48518929176224c444e892b176e2ffc0a9801b00161ee462b899712da00b406b831f145a03f453f80471a2a09c416e900082a7006c3b7800b0f2a24a45d882f912662cc4851892b176e04fc494855117622ffc3da829318ae340429f873d0c4e3b1c0a8c8751c6a02ac010819f192607042a78636828f00ec0058d451502051c635800b13661ee454b814d871e01c20a3c79500162afc4948bb11366305454b8145871e0464714403b8bf238a43018605028e002c0a2814d00762ed41c7839701f639ccb0b403b976a4fc41cd8d9100761e54115892b126223fc5b58172829b0ca4a72414981aa31a475d81528277331409d4147828a17cc714800b010202520a2c5ff242d00b6323802d06f61c4c0a48e0a80e7050c0394037812216ec05085151fbe04940e583f1006d00e67cb828f007104fe5f4897c80cf03ac3db40218bfe1b9403381a4802b145c06883970006036400a8d610f7e171c16782d1129623fc010413b8eca0692090c00b071e03ec075411780160e3c07d93f0821f0ef4085c7e905a61dda080c5171d2d00d601a874481f739cc8eb40f5858a0fea078c0d900060344392803e81d31cc407440c98c6618c421884ff0379002e00580c90359039e0df85c118c903966eb894d11da22dc06e40e19c9a415206fc12f09b9001614987b5000a1d9439e81a5037a170431940d58c8e035432283a5074e0424930856e819f049c05a805a8193002c71440638caa194c0fa8845111636bc2ce85250a46144201dc38f21aa11b2005c03b2762002c17b8394801700ec0058fc5276100ee04a803b00c6039c0128cbf1f8a09e465d8302807700ec012406380c603741938083197e036c7e2857f04f2002c6cc825880c7018c06e87cd017e01340538327010632fc06d8fc504f207fc0648647014201dc28e841f1f82156411188c50a0237f2031c09500c6028406e80f110f60c9c081808281930bac17482791b323ce4012406389aa018c3ac838f072e046426e406380c6036c0124063828e153426a80a705d2018c2a4837b00163da4261805b02aa06ac00d84f10306490406480e4819b3db401740218d66000c06c86bb00421af200ac3970f7e00544a582330d5103162e28760816b1924325814e815b145c3ca85bb190d02163ca8bab19b501fe0d4815480e7049c0aa405188a20b4a018c14900b5008e0a78150802b145c1cb87bf129621a408e819a801f17c43f3400585262032001c00300ea008c0bf80b1000a003c00a80a680570c4c0414015880a037401286690109003e011817f0162000c03a802b09aa0014068805100ee02fc392804d088e003c48989111232246c62788ff16621fe483180a1002a00c431f80728063140436e86df01b21b5c04181c1117e164431b85b90b821b142fd85f70f5e06940b08359077a0a2c1e4401580a201dc01180d1017e003c4898d330e4a032c69c80dc801f034403b80bf0e4a40c406e400581a2014403b8023017e00ac26a804d001e001405380910a0216ec28b872501b2042c76a88db12220efa003c579020600542b680e10a410016223802b09aa000c007804d01a2014403b8023017e1b7c36e80310a9a024408588f30a2e20ec480879110b6219445a85bb0e4a0364823853100fe17ec2fb80ad000a001c24183cd0b461b1433e815f051214aa056c3f7110a223c2148d5280ff145c2ce8f97090601fa018c0910b76145c03b80d90142041c0769047252e233c43280311f2e22d4223853100ff0fdc0af89568063041c053807f0141008e028807700561354026800f000601d436b80290f9a02c42df80310142041c28e88650f2224e441e885b17c21e84831859f09ba0d64053812b00461612018c003006200a2047c59d1e4e18ca018c07501ba00c4042c31d011101ce5ca94b51d0500c60fd8024805300ac26a80290f9a02c2014c02b09aa013404885bb0a2e03440288077001e000c06c879b0dce01cc0508107208e4a5c01880ad022e1a34014407380a2000c03a809501ba190439a81ae8057000c0cb802a802f190400b8b75016a06a4a91810f0866323a037c0a1020e51da015c09501a2003c0158091000601d4024c077009225346eb80578312041a024c18901d900ae00180d1001e00ac067805100ee000402489511662252c433894d1a66313c04180b100ea1b5c02782f101be015c26e8099014e01bc3d79221080e39e461780a080df029c0a3906300e6028202bc0b100ea015c1c089670111015e1cb80b100ea1ec406c86d70f5e0d6400d833f067a1dbc04c823904ba029c03784ab09ee015c0b181ec80df086421f84b100ad0146001819680571ec40154049a0ae375c1cc80de8083062c297401d803a0dec17482e71b16) (ReplayFast.packedGroup 6 0x64039805b0352457c9eb830080330e5c3dc89511662253403b809101b2028407685150a1a315462882d1059e109400488b30a0606dc31b81c10031009e061810680331ee44a68c4f00ee024406c80a101da1454286855705a20b3c0434017802a135400d8001012a190c00984dd072e1ee44a88b31129a313c00580910dfe56d42dc8d3b0106015443d4015aade000400a801700260e5c84540179c52006400a80010ce6006c37f90850be6192400b814b02861eb403282e7112e4ec200cc0010c86565a00bc0732b69004e05a80130286033a009c8fb24420d441aa83a7048e004c0328133029600c200ad4571c52006c00080170f2a24ac4948bb1132e002c00d80150002005ca6d846d29860c6437f85f30bfe280c07180190c061814186889510ea0c54543896d0f2a15944988b6b1492048c0f48d148033206c16a878f05920b441678a8712da11dc3ca83eb00e624ac0b695b5176e009c01d40178dfe02d41bd90fb06aa052c0a195a4802b190c000400596621872000c0370016005c00d8005005206b404885170b7613542fc80d10c7601dc0008dd9002a395400c894b09ba04ac47f837b11ee1af200bc0370036002c0148005012a005c26a84dd072e0344048863b00ee000482b894d1296254447f8b310d7a08ec11980450f1e0122022c0571a2e18ec03b8397012220ec16880330312044a019c5cb0d25005e04a803701a2135400d800b0052024406c80050c9e00cc044863b00ee000400b80a1020e01bc1138515129a252c91f8c511a2e313c47f85530d7610945c380f50fea22942e58484807316ec2fc8bc5033a01f441680210047236c1e186328043145c5db8020802f190431f810d029e005c01181a9074a4a1a00bc7ad002d00de58e8005133a4ec2019c01b000a1c2c87d81430ee60072016c00b048500460058274800b00140058091002213540688075003600a43b7802d0b76145c2fc80d101b201dc0008dd91caa320400c894d1296254403480af1a2e23fc5988e350a5e14f435e861d0c620fac03d81d5045e00ba016c00b012201d401682f10b76145c26a85f901b219cc01980891fbe020c09680a1024a3cbc04b8037129a252c68b89e310d2234402240378bf234043da82930e7a00da019c00b012216ec28b84d50bf201d400d876f05aa035c4a6894b12a201a468b883b10d22cc471a88d10a62167469d8038805b16ec28b84d50bf2036407580cb0f7208b44a6894b12a2345c2018869166214c44178f970c3a04f2008c00509aa0044000807700ea034400d800b00520244016878f00de02540198081011100ce002801b001600a40688075002201dc26a8001005a0254048878f00de00cc0ae81a900fd00ce00284d501a2006c00580290022000403b8091005a1e3c0378071129623fc35e89511662253469988ed05aa01d428d85190106070401990a31a7612a42ea85290cb2073412d87e28067146c28c800100ee180c30280dd2b520332016c00509aa0044000807700ea034400d800b0052024401680330112019c040c31f010601fc2f980e480ff040c740856f0af2104c36880a680cf13540658ddf00cd00ce005800509aa024400d802901a201d40088077000200b40198071129a252c68b883b11fe1aec23d8081010605740d1807e8103001426a80d10036002c01480110002024403a8077005a01c44a588ff0d7611ec4a6883b0d7a07541158d170066060401381550252020426e823302ed02061bd80f2804f16e40a581430a5e14c40328257004d01c626a8d950f6e048426e403389aa032c47a80dc805b0364050810700de1bdc1138c51015625344a58d17189e23fc71a8f2f0d7a1aec21281d501250046002800b0122004428a80a1005a53c409784dd01aa04a407c8070805b0014005809100221454050801b0052013c03a8091010204fc3238129028219140458c0d0ea2042404180dd005a029c07f809f192615ac47784131742113a016c69b086e1a42008c011000a006c005802909aa034c016808929e200cc4a589b30f72053426e403380ea02445ff80e1020900b6002801b001600a400880d309aa01d404880d7005a191c4a688ed107600cc09f80e10c8a061c084830281a706b405084d500ea002c048801b01ae25344768c4f1e5e104c64980a70d36022c0698212802300140d6800500160042070c0fd1926029a06bc9b30f7213741c7811880772edc43a82d106850016ab780050f2900e631880a50902140c0638821116500864348531027a3e5a002c021007624a45d887b5125621a45db800b00fa26cc0028ac315e216ec28b873d007214c2002c9291762008403e803b00361dbc0058005158e145c2dd87810f4900164948bb105261ed4495886900361dbc406873d1156001408e804792662cc44958bb70b762344ae1400592522ec46eb8c5713661ee41c78933166215444958bff001625e45628a9715020464534804701ae07045198ebb155639dc00240d792522ec44998b3112562ffc2548004808f2a040708abe80431e54010803b12522ec40238af11bae2bba023c0fb12522ec401d80210016006c3b7804729824df406b87b9022e38a207dc929176200ec010800b00361dbc02394c126fa035c57d83a112662cc42a8892b176e0bc456b93690a2a116c2068e351a0221d42a780ab0c6e))) (q (q (ReplayFast.packedGroup 6 0x401e400b800202ca003c7950ba224aa000c001000b026c0b240018002003c008845f018600140058001001e001c00880dd08be01dc3e680bf009a02442dd851701b2000c068800d0e4a536426e89131222005468b88ff0bee17ec29886bd0d7603c411d8239090602f40174007801e0004005800501220b5403a80110f9a117c02c801709ba030c02685bb00ee145c64080a7017e0364068872508d2004c0df835f0032020c0ae8747000d004e2dd85170026236c46c88ff0eba17ec01f40138b7618742188012803316ec28b81310302030468b880a802700fc3f4928e80230014027400f812a0044009863d000a01dc0058091020e000402685bb01ba145c06c800d0006034426e800f002b1c9447194d8802718ec008c001009a002c00280910b76041c04a80a10a2e036403a801709ba004403b819901ba004c359801f017e005400c861d225a428c21884ff00361bbc3b880c90322081c7db401b803623b462780970ba9006e46789130b3a341424388791011004e002801100ee025400b84dd020e0004050800b01221f3400940198b76145c16a88dd11b6236468b8c4f10d2089429880971e264f2200ac5bb0332145c0208d3b07e6237446d88df11b2313c0c88da30be2412c22d86ef01d1004e068800300ea01342dd851701b202fc39284691b561d7421388d9121e1874851841d021d00460028095002e1374000800b020e190c06880dd05aa061403a804d0122145c23480110116020a008c5bb0a2e01041f585bb0a2e064c12a8d3b0176196c67488dc801f1f3405f4005800a18f43ca8001000a2c7400887cd001a003c026892b176e004c28b85bb0a6202e4320863f021a02dc2c58157070605e417686650f5d004e4988b6b00022c7400887cd001e002c5638ac515922d34101910f292d00463ca800b0002013458e82f10f62137c016892b176e16ec298893316620b5430e921712662cc449485510bea412c07389bf1dda4722007cb1d05e20004002864f05aa01343d8800b0ce6117c0c284df001a00b40088795125624c44948933176e21a46d18551166216ec298852f002a2edc2dd852f172621a430e801915b22b5c5289115174610c40078685002639fc34640198b7614bc29885f520c2412c89689bf1e8a1f540b840158b762a640c78aa2801b00041bd800d00390016002809509ca002c0008005012a00545618795009a16ec28b808d15a6190c0114015812a001427280190002013428b8015000a007c04a8795125624cc598892912622dac6d1801705e20234321801b004e145c2f88431176e14bc1f58531172604042a8886900f2187401087e710ea0b4423b840f10120a4408580e702d5009e28b8a99004717d40c6402195aa17d4830904b225a26fc0b8401b826a063456c4019802a025400b8001000a007c359804d0f62002c5648a970f2a24ac494893310d22cc427284310aa225e426f8abf0be217d48308c3b0c62167409c84ff07a6027200ac001009a16ec002809500021ec4005801509ca137a00ac001000a013404a85c109ca025400b800b152e0004002801f0f2a24a402685f10aa224c45b5892b159225e455f85f520c2412c3218ac5142e2e7c212887501de0b44028400987460fe2002c0010016001400b87cd05aa013402f8009130a2bcc5618af1153a145c3ca892b126224cc6d18b3110ea003e2dd843105a205bc167848300290026a9982d500121e540268517125621d45db8b93020224cc59889311b4623fc5ff892905aa017c17880190be20b442dd861d02de120c240800f08ee22ac20782390d7a1cac39d804715fa117c09a4019954619542ec80ad0026073c05288368013017c02687b112f22b1c5648a970f2a24ac4988bff10d223fc6d18b6b0012137c22f8ac52b961c946828b4d0b32164c23980851f72018a004c7951262368c20e892b17fe32bc4998b31125217644bc804d200217c4168801902de11f424184770012103c44685fb037631041fa40198f2a24cc59889290aa224c46d18979009a17042de806b0e4a2b1422f8abf20c217d4156811a802f0004005837b075200348eb400580021f3400240118f9a0002002d1ef00020134a84879512662cc449489311b4624ac5db80110a2e2e4c00285f12a36145c2dd8d9d07d610c436c900105a200562328012800b546c000804d2a121e544958bb700222e4c28b8933166224c46d18bff12521b64657800514fa17641d18013883a18741fc4005aa1227ac0f2837b1635000600580010026005c00a8091000a18f403a400589aa022406c80df0b7617e4198801b12962544002801880370cc42dd85f900fa1ee40118019976e3b5c5db85170a5e0fac130883f0041005e000863d002a01d4009800b002a024428b84d50b7617e416a80010d66005c26e8cfb087e25344a5895100d2345c4348b310a6214bc71a8f970b3a34ec1f580a30996121c06388211151005e009800b002a024428b85bb09aa0dec37e88b516d10056ab7832900260004359801b0ede002c52785f9246a16ec2fc8517002a25344a589511a2e21a459880330a6214bc2ce8f970c3a18c41e78863027900562dd85f90a2e01f45e282930f6a00e41e1803509ae023a009c0010c7a00540d680150036000404a801309ba0bc426a86ff0ede002c3218027002e018424e8143024e) (ReplayFast.packedGroup 4 0x32c005801f000601dc03a8015012243b4026851701a216fc3ce8941120614f449f8d3311da24e43b7854d003217ec17a8009133d00660088017018a0b3416585170b7e1e744a089030a7a250c598893910be24fc69987df023a120c23b88910fa610a439d820f0cf9003e00380110016007c0018075002a024487680a70086137400c84450142041c0074019800e004400b800b003e000c03b8075002a0244876804d0a2e03442df879d1282240c29e8943166224fc68b876f010607040c080530c3a1c9c01f88ab0e760ef200ac0950022005c003800b003e000c026807701a216fc3ce8941120614f449c885f0086137400c80a1020e005428e8c3b0eba120c2f8813702721cec0174019800e03740d7800701ba006407b4017800e0362008c011000f001c006400592920012009ccbf0009003e00b9406800f002c00f800700862c72003d3b10016004c00d8b1d0e1a485c026800f04860454088800680272c7400d863b0025006e00e800f00160134681801a803b002c00f800f003a3242007c329001d0086026800a803b2f443098ff7000a2a84ac78a9c803716fc7a64013800a32fc7e280db03f2004c867854907fe3e8a00cc0050f5232fa00bc2d500090006000806c802b000402e4013800247d2008c0010161003e0008a5e801b)) (q (ReplayFast.packedGroup 3 0x2e004863b000e002c007802b0195002e003801100160134009800f003e010c26e817512862cc400885bf0029004e005845f0011003e00880070016007c00180d1009a379449f88ed000e004403a801303ca05a2004c0070022002c00f800301a2013403b876f0b7e0024327800f0142041c28e92511182236c83180a7002a02640488de50fbe44b422d893f0906345c08f87f4802b001c083804a801f0254003800b00121c3401240098022001c00b800b009a16fc03b801f01a2000c3b780750f3a24fc4a089431a2e240c598853d002a024428b90ed001e032c00480a1015244b420188ae8013001c0088017001e) (ReplayFast.packedGroup 1 0x680090c76004400380210016024400080030b8a1e7449f8d17206e02e400486470009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462287 : (runProg 6 (evenMask 217) (s2462287,get4 s2462287 0) p2462287).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  intro h28 h32 h44 h48 h52 h58 h59 h61 h84 h105 h113 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462287 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z895 u84 84),Z3993,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1730,(R u48 Z2389 48)⟩,⟨⟨(R u71 Z309 71),Z3620,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1110,Z4066,Z1110,Z1110⟩,Z1866,(R u113 Z2623 113)⟩,⟨⟨Z507,Z3805,Z507,Z507⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4156,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,(R u48 Z2028 48),Z2782⟩,⟨⟨(R u70 Z676 70),Z3921,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1525,Z2265,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3420,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u28 Z953 28),Z4011,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1757,Z2427⟩,⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1912 6),Z2685⟩,⟨⟨Z575,Z3837,Z575,Z575⟩,(R u32 (R u28 Z1388 28) 32),(R u57 Z2080 57),Z2805⟩,⟨⟨(R u71 Z717 71),Z3939,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,(R Z2300 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3489,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z4029,Z1032,Z1032⟩,Z1795,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨Z434,Z3718,Z434,Z434⟩,⟨(R u57 Z1220 57),Z4114,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1949 70),(R Z2724 u61 61)⟩,⟨⟨Z607,Z3877,Z607,Z607⟩,(R Z1452 u61 61),(R (R Z2164 u105 105) u122 122),Z2823⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3957,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1590 32),(R u48 Z2333 48),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3546,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),(R Z4047 u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1835,(R u113 Z2571 113)⟩,⟨⟨Z469,Z3762,Z469,Z469⟩,⟨Z1286,Z4133,Z1286,Z1286⟩,(R u71 Z1991 71),Z2758⟩,⟨⟨(R u6 Z641 6),Z3903,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1485 32),Z2203,Z2850⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3975,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u113 (R u65 Z1685 65) 113),Z2363,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3378,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z3997,Z907,Z907⟩,Z1741,Z2394⟩,⟨⟨(R u71 Z313 71),Z3635,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z4071,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,(R u113 Z2632 113)⟩,⟨⟨Z516,Z3823,Z516,Z516⟩,⟨(R u32 (R u28 Z1376 28) 32),Z4160,(R u32 (R u28 Z1376 28) 32),(R u32 (R u28 Z1376 28) 32)⟩,Z2043,Z2788⟩,⟨⟨Z686,Z3927,Z686,Z686⟩,(R Z1530 u96 96),(R Z2272 u112 112),(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3430,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z974 u52 52),(R Z4015 u84 84),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1768,(R Z2432 u112 112)⟩,⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1158,Z4089,Z1158,Z1158⟩,(R u6 Z1920 6),(R Z2695 u84 84)⟩,⟨⟨(R Z579 u92 92),Z3858,(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 (R u28 Z1393 28) 32),Z2122,Z2809⟩,⟨⟨(R u71 Z726 71),Z3943,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,Z2306,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3498,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1041,(R Z4033 u84 84),Z1041,Z1041⟩,Z1800,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨Z443,Z3724,Z443,Z443⟩,⟨(R u57 Z1229 57),Z4119,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1958,(R u113 Z2733 113)⟩,⟨⟨Z616,Z3881,Z616,Z616⟩,Z1457,(R (R Z2168 u105 105) u122 122),Z2834⟩,⟨⟨Z792,Z3961,Z792,Z792⟩,(R (R u32 Z1611 32) u64 64),Z2339,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3560,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4052,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1839,Z2579⟩,⟨⟨Z478,Z3776,Z478,Z478⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z4137,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,(R u71 Z1999 71),Z2762⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1492 32),(R (R Z2219 u105 105) u123 123),Z2856⟩,⟨⟨Z849,Z3979,Z849,Z849⟩,Z1698,(R Z2376 u112 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z4003,Z919,Z919⟩,Z1745,Z2399⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3644,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,(R Z2645 u123 123)⟩,⟨⟨Z525,Z3827,Z525,Z525⟩,⟨(R u32 (R u28 Z1380 28) 32),Z4164,(R u32 (R u28 Z1380 28) 32),(R u32 (R u28 Z1380 28) 32)⟩,(R Z2062 u112 112),Z2793⟩,⟨⟨(R u7 Z695 7),Z3931,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1535 32),Z2278,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,⟨Z1011,Z4020,Z1011,Z1011⟩,Z1774,(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3692,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1176,Z4106,Z1176,Z1176⟩,(R u6 Z1925 6),(R Z2699 u84 84)⟩,⟨⟨Z590,Z3862,Z590,Z590⟩,Z1428,(R (R Z2140 u44 44) u58 58),Z2813⟩,⟨⟨(R u71 Z732 71),Z3947,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,(R (R Z2325 u105 105) u125 125),Z3211⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3514,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1053 u69 69),(R Z4038 u84 84),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1824 u44 44) u52 52),Z2560⟩,⟨⟨Z453,Z3739,Z453,Z453⟩,⟨(R u57 Z1235 57),Z4123,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1968 7),Z2742⟩,⟨⟨Z625,Z3885,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),Z2188,Z2838⟩,⟨⟨(R u1 Z804 1),Z3967,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1649 1),(R u48 Z2343 48),(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3582,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1091 70),Z4057,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,(R Z2593 u122 122)⟩,⟨⟨Z490,Z3784,Z490,Z490⟩,⟨Z1322,Z4148,Z1322,Z1322⟩,(R u71 Z2004 71),Z2767⟩,⟨⟨Z656,Z3911,Z656,Z656⟩,(R u32 Z1497 32),Z2251,Z2862⟩,⟨⟨Z860,Z3983,Z860,Z860⟩,Z1707,(R Z2381 u112 112),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3412,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u84 84),Z4007,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1749,Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3653,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨(R u28 Z530 28),Z3831,(R u28 Z530 28),(R u28 Z530 28)⟩,(R u28 Z1384 28),(R u57 Z2072 57),Z2800⟩,⟨⟨(R u7 Z703 7),Z3935,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1541 32),Z2287,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3465,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z4025,Z1019,Z1019⟩,Z1783,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨Z421,Z3710,Z421,Z421⟩,⟨Z1193,Z4110,Z1193,Z1193⟩,(R u70 Z1941 70),Z2710⟩,⟨⟨Z599,Z3873,Z599,Z599⟩,Z1445,Z2154,Z2818⟩,⟨⟨(R u48 Z746 48),Z3951,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1584 u96 96),Z2329,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3524,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1060 6),(R Z4043 u84 84),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1828,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z460,Z3758,Z460,Z460⟩,⟨Z1274,Z4128,Z1274,Z1274⟩,(R u7 Z1976 7),Z2754⟩,⟨⟨(R Z631 u69 69),Z3897,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1481,(R (R Z2194 u44 44) u59 59),Z2843⟩,⟨⟨(R u65 Z821 65),Z3971,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1673 65),Z2354,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3596,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1851,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z501,Z3791,Z501,Z501⟩,⟨Z1336,Z4152,Z1336,Z1336⟩,(R u48 Z2019 48),Z2776⟩,⟨⟨(R u70 Z668 70),Z3917,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2258,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z880,Z3987,Z880,Z880⟩,Z1721,(R u48 Z2385 48),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3373,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3994,Z898,Z898⟩,Z1731,(R u48 Z2390 48)⟩,⟨⟨(R u71 Z310 71),Z3625,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1113 7),Z4067,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,(R u113 Z2624 113)⟩,⟨⟨Z510,Z3806,Z510,Z510⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z4157,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,Z2034,Z2783⟩,⟨⟨(R u70 Z677 70),Z3922,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1526,Z2269,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3422,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u28 Z959 28),Z4012,(R u28 Z959 28),(R u28 Z959 28)⟩,Z1758,(R Z2429 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z4086,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1914 6),Z2687⟩,⟨⟨(R Z576 u92 92),Z3839,(R Z576 u92 92),(R Z576 u92 92)⟩,(R u28 Z1389 28),(R u57 Z2081 57),Z2806⟩,⟨⟨(R u71 Z720 71),Z3940,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,(R Z2301 u61 61),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z1034,Z4030,Z1034,Z1034⟩,Z1796,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨Z437,Z3719,Z437,Z437⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1950 70),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z610,Z3878,Z610,Z610⟩,(R Z1453 u61 61),(R Z2165 u105 105),Z2824⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3958,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 (R u28 Z1593 28) 32),Z2334,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3550,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z4048,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1836,(R u113 Z2573 113)⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,⟨(R Z1294 u58 58),Z4134,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1993 71),Z2759⟩,⟨⟨(R u6 Z642 6),Z3904,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1488,Z2205,Z2853⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3976,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1693,Z2365,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,Z3998,Z911,Z911⟩,Z1742,Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3639,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z4072,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1881,(R u113 Z2633 113)⟩,⟨⟨Z519,Z3824,Z519,Z519⟩,⟨(R u28 Z1377 28),Z4161,(R u28 Z1377 28),(R u28 Z1377 28)⟩,Z2049,Z2790⟩,⟨⟨(R u7 Z688 7),Z3928,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1531 u96 96),(R Z2274 u112 112),(R u128 Z2903 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3441,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,Z4016,Z1004,Z1004⟩,Z1769,(R Z2433 u112 112)⟩,⟨⟨(R u1 Z382 1),Z3689,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1163,Z4102,Z1163,Z1163⟩,(R u6 Z1921 6),(R Z2696 u84 84)⟩,⟨⟨Z580,Z3859,Z580,Z580⟩,(R u32 (R u28 Z1394 28) 32),Z2126,Z2810⟩,⟨⟨(R u71 Z727 71),Z3944,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2311,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z189,Z3500,Z189,Z189⟩,⟨Z1045,(R Z4034 u84 84),Z1045,Z1045⟩,(R (R Z1820 u44 44) u52 52),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨Z448,Z3733,Z448,Z448⟩,⟨(R u57 Z1231 57),Z4120,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨Z618,Z3882,Z618,Z618⟩,Z1462,(R Z2169 u122 122),Z2835⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,(R u48 Z2340 48),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3566,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1079,Z4053,Z1079,Z1079⟩,Z1841,Z2580⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z4138,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,(R u71 Z2000 71),Z2764⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1493 32),(R (R Z2220 u105 105) u123 123),Z2857⟩,⟨⟨Z852,Z3980,Z852,Z852⟩,Z1701,(R Z2377 u112 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3386,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z4004,Z935,Z935⟩,Z1746,Z2401⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3645,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,Z2674⟩,⟨⟨Z526,Z3828,Z526,Z526⟩,⟨(R u32 (R u28 Z1381 28) 32),Z4165,(R u32 (R u28 Z1381 28) 32),(R u32 (R u28 Z1381 28) 32)⟩,(R Z2063 u112 112),Z2794⟩,⟨⟨(R u7 Z697 7),Z3932,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1536 32),Z2281,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3454,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z4021,Z1013,Z1013⟩,Z1777,(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u32 Z1178 32),Z4107,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨Z592,Z3863,Z592,Z592⟩,Z1434,(R (R Z2141 u44 44) u58 58),Z2814⟩,⟨⟨Z735,Z3948,Z735,Z735⟩,(R Z1581 u96 96),(R Z2326 u125 125),Z3231⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3517,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1055 u69 69),(R Z4039 u84 84),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z454,Z3746,Z454,Z454⟩,⟨Z1237,Z4125,Z1237,Z1237⟩,(R u7 Z1971 7),(R u113 Z2745 113)⟩,⟨⟨(R Z627 u69 69),Z3886,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R (R Z2191 u44 44) u59 59),Z2839⟩,⟨⟨(R u1 Z806 1),Z3968,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1653 1),(R u48 Z2345 48),(R u128 (R Z3311 u112 112) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3589,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1848,Z2594⟩,⟨⟨Z493,Z3786,Z493,Z493⟩,⟨(R u28 Z1325 28),Z4149,(R u28 Z1325 28),(R u28 Z1325 28)⟩,Z2005,Z2768⟩,⟨⟨(R u70 Z661 70),Z3912,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2252,Z2863⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,Z1710,Z2382,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3413,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u84 84),Z4008,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1751,Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3654,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1904 u69 69),Z2679⟩,⟨⟨Z555,Z3832,Z555,Z555⟩,(R u28 Z1385 28),(R u57 Z2074 57),Z2801⟩,⟨⟨(R u7 Z706 7),Z3936,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1543 32),Z2294,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3467,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,Z4026,Z1022,Z1022⟩,Z1786,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z425,Z3712,Z425,Z425⟩,⟨(R (R Z1210 u84 84) u96 96),Z4111,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u70 Z1944 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1449,Z2156,Z2819⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3952,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1585 u96 96),(R u48 Z2330 48),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3531,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1063 6),(R Z4044 u84 84),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1829,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z463,Z3759,Z463,Z463⟩,⟨Z1275,Z4129,Z1275,Z1275⟩,(R u7 Z1977 7),Z2755⟩,⟨⟨Z633,Z3900,Z633,Z633⟩,(R u32 Z1482 32),(R (R Z2195 u44 44) u59 59),Z2846⟩,⟨⟨(R u65 Z824 65),Z3972,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u113 (R u65 Z1676 65) 113),Z2360,(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3613,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z503,Z3792,Z503,Z503⟩,⟨(R Z1348 u59 59),Z4153,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u48 Z2022 48),Z2779⟩,⟨⟨(R u70 Z670 70),Z3918,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,Z2259,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z889,Z3988,Z889,Z889⟩,Z1722,(R u48 Z2386 48),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3375,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3995,Z902,Z902⟩,Z1733,(R u48 Z2392 48)⟩,⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2626⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,⟨(R (R Z1373 u92 92) u123 123),Z4158,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,Z2038,Z2784⟩,⟨⟨(R u70 Z679 70),Z3925,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1528 u96 96),(R Z2270 u112 112),(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3424,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u28 Z962 28),Z4013,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1760,(R Z2430 u112 112)⟩,⟨⟨(R u1 Z376 1),Z3665,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z4087,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1915 6),Z2690⟩,⟨⟨(R Z577 u92 92),Z3840,(R Z577 u92 92),(R Z577 u92 92)⟩,(R u28 Z1390 28),(R u57 Z2083 57),Z2807⟩,⟨⟨(R u71 Z721 71),Z3941,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,(R Z2302 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z161,Z3495,Z161,Z161⟩,⟨Z1035,Z4031,Z1035,Z1035⟩,Z1798,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨Z440,Z3721,Z440,Z440⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1951 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z612,Z3879,Z612,Z612⟩,(R Z1454 u61 61),(R (R Z2166 u105 105) u122 122),Z2829⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3959,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1595 32),Z2335,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3557,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z4049,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1837,(R u113 Z2574 113)⟩,⟨⟨Z473,Z3764,Z473,Z473⟩,⟨Z1312,Z4135,Z1312,Z1312⟩,(R u71 Z1994 71),Z2760⟩,⟨⟨(R u6 Z644 6),(R Z3905 u84 84),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,Z2214,Z2854⟩,⟨⟨Z845,Z3977,Z845,Z845⟩,Z1695,Z2372,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z4001,Z913,Z913⟩,Z1743,Z2396⟩,⟨⟨Z315,Z3641,Z315,Z315⟩,⟨(R u7 Z1126 7),Z4073,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,(R u113 Z2636 113)⟩,⟨⟨Z521,Z3825,Z521,Z521⟩,⟨(R u28 Z1378 28),Z4162,(R u28 Z1378 28),(R u28 Z1378 28)⟩,(R Z2059 u112 112),Z2791⟩,⟨⟨(R u7 Z691 7),Z3929,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1533 u96 96),(R Z2275 u112 112),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3443,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1006,Z4017,Z1006,Z1006⟩,Z1772,(R u48 Z2437 48)⟩,⟨⟨(R u1 Z383 1),Z3690,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u32 Z1172 32),Z4103,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1923 6),(R Z2697 u84 84)⟩,⟨⟨Z583,Z3860,Z583,Z583⟩,(R u28 Z1395 28),Z2135,Z2811⟩,⟨⟨(R u71 Z729 71),(R Z3945 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2317,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3505,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1048,(R Z4036 u84 84),Z1048,Z1048⟩,(R Z1821 u44 44),(R u113 Z2537 113)⟩,⟨⟨Z450,Z3735,Z450,Z450⟩,⟨(R u57 Z1232 57),Z4121,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1965 7),(R u113 Z2738 113)⟩,⟨⟨Z619,Z3883,Z619,Z619⟩,Z1468,Z2170,Z2836⟩,⟨⟨(R u1 Z798 1),Z3965,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),(R u48 Z2341 48),(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3579,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1086 70),Z4054,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1845,Z2583⟩,⟨⟨Z484,Z3780,Z484,Z484⟩,⟨(R (R Z1320 u89 89) u122 122),Z4139,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2765⟩,⟨⟨(R u6 Z651 6),Z3909,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1494 32),(R Z2221 u123 123),Z2858⟩,⟨⟨Z854,(R Z3981 u84 84),Z854,Z854⟩,Z1704,(R Z2378 u112 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z4005,Z939,Z939⟩,Z1747,Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3651,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1132,Z4078,Z1132,Z1132⟩,Z1895,Z2675⟩,⟨⟨Z527,Z3829,Z527,Z527⟩,⟨(R u32 (R u28 Z1382 28) 32),Z4166,(R u32 (R u28 Z1382 28) 32),(R u32 (R u28 Z1382 28) 32)⟩,(R u57 Z2067 57),Z2796⟩,⟨⟨(R u7 Z700 7),Z3933,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1537 32),Z2283,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3456,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1015,Z4022,Z1015,Z1015⟩,Z1778,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3707,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u32 Z1181 32),Z4108,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1938 70),Z2703⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,Z1436,(R Z2142 u58 58),Z2815⟩,⟨⟨Z739,Z3949,Z739,Z739⟩,(R Z1582 u96 96),(R (R Z2327 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3519,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1056 u69 69),(R Z4041 u84 84),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1826,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z457,Z3749,Z457,Z457⟩,⟨Z1269,Z4126,Z1269,Z1269⟩,(R u7 Z1973 7),(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R Z2192 u44 44),Z2840⟩,⟨⟨(R u1 Z809 1),Z3969,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1661 u49 49),Z2346,(R u128 (R Z3312 u96 96) 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3591,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1095 70),Z4059,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z495,Z3787,Z495,Z495⟩,⟨(R u28 Z1330 28),Z4150,(R u28 Z1330 28),(R u28 Z1330 28)⟩,Z2011,Z2770⟩,⟨⟨(R u70 Z664 70),Z3915,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2253,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z866,Z3985,Z866,Z866⟩,Z1715,(R u48 Z2383 48),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3415,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z948 u84 84),Z4009,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1752,Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3656,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1905,Z2681⟩,⟨⟨Z557,Z3833,Z557,Z557⟩,(R u32 (R u28 Z1386 28) 32),(R u57 Z2076 57),Z2802⟩,⟨⟨Z709,Z3937,Z709,Z709⟩,(R u32 Z1544 32),(R Z2297 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3486,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z4027,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1789,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z428,Z3713,Z428,Z428⟩,⟨(R (R Z1214 u84 84) u96 96),Z4112,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,(R u70 Z1946 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z602 u5 5),Z3875,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1450 u61 61),Z2158,Z2820⟩,⟨⟨(R u48 Z752 48),Z3955,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 (R u28 Z1588 28) 32),(R u48 Z2331 48),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3539,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1067 6),(R Z4045 u84 84),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1830,(R u113 Z2568 113)⟩,⟨⟨Z466,Z3760,Z466,Z466⟩,⟨Z1277,Z4130,Z1277,Z1277⟩,(R u7 Z1978 7),Z2756⟩,⟨⟨(R u6 Z635 6),Z3901,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1483 32),(R Z2196 u59 59),Z2847⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3973,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u65 Z1679 65),Z2361,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3614,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1103 70),Z4063,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z504,Z3801,Z504,Z504⟩,⟨Z1365,Z4154,Z1365,Z1365⟩,Z2023,Z2780⟩,⟨⟨(R u70 Z673 70),Z3919,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,Z2263,(R u128 Z2887 128)⟩,⟨⟨(R Z892 u84 84),Z3991,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1724,(R u48 Z2387 48),Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3376,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z3996,Z905,Z905⟩,Z1736,Z2393⟩,⟨⟨(R u71 Z312 71),Z3633,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1118 7),Z4070,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1875 u5 5),Z2627⟩,⟨⟨Z513,Z3820,Z513,Z513⟩,⟨(R (R Z1374 u89 89) u123 123),Z4159,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2040,Z2787⟩,⟨⟨Z682,Z3926,Z682,Z682⟩,(R Z1529 u96 96),(R Z2271 u112 112),(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3427,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z4014,Z963,Z963⟩,Z1763,(R Z2431 u112 112)⟩,⟨⟨(R u1 Z377 1),Z3666,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1156 71),Z4088,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1918 6),Z2694⟩,⟨⟨(R Z578 u92 92),Z3854,(R Z578 u92 92),(R Z578 u92 92)⟩,(R u32 (R u28 Z1392 28) 32),Z2117,Z2808⟩,⟨⟨(R u71 Z723 71),Z3942,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2304,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z162,Z3496,Z162,Z162⟩,⟨Z1039,(R Z4032 u84 84),Z1039,Z1039⟩,Z1799,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z442,Z3722,Z442,Z442⟩,⟨(R u57 Z1226 57),Z4118,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1952,(R u113 Z2732 113)⟩,⟨⟨Z613,Z3880,Z613,Z613⟩,Z1456,(R (R Z2167 u105 105) u122 122),Z2832⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3960,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 (R u28 Z1598 28) 32),Z2336,Z3257⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3559,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z4051,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1838,(R u113 Z2577 113)⟩,⟨⟨Z474,Z3775,Z474,Z474⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z4136,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,(R u71 Z1997 71),Z2761⟩,⟨⟨(R u6 Z647 6),(R Z3906 u84 84),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1491,(R (R Z2217 u105 105) u123 123),Z2855⟩,⟨⟨Z846,Z3978,Z846,Z846⟩,Z1696,Z2374,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z4002,Z916,Z916⟩,Z1744,Z2398⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3642,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2639⟩,⟨⟨Z522,Z3826,Z522,Z522⟩,⟨(R u28 Z1379 28),Z4163,(R u28 Z1379 28),(R u28 Z1379 28)⟩,(R Z2061 u112 112),Z2792⟩,⟨⟨(R u7 Z694 7),Z3930,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1534,Z2276,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3445,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1008,Z4018,Z1008,Z1008⟩,Z1773,(R u48 Z2444 48)⟩,⟨⟨(R u1 Z385 1),Z3691,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u32 Z1174 32),Z4104,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1924 6),(R Z2698 u84 84)⟩,⟨⟨Z586,Z3861,Z586,Z586⟩,(R u28 Z1399 28),(R (R Z2138 u44 44) u58 58),Z2812⟩,⟨⟨(R u71 Z730 71),(R Z3946 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,(R (R Z2323 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3509,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1051 u69 69),(R Z4037 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2541⟩,⟨⟨Z451,Z3737,Z451,Z451⟩,⟨(R u57 Z1234 57),Z4122,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1967 7),(R u113 Z2739 113)⟩,⟨⟨Z622,Z3884,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),Z2181,Z2837⟩,⟨⟨(R u1 Z800 1),Z3966,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1647 1),(R u48 Z2342 48),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3581,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,Z2586⟩,⟨⟨Z487,Z3782,Z487,Z487⟩,⟨(R (R Z1321 u92 92) u122 122),Z4147,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u71 Z2003 71),Z2766⟩,⟨⟨(R u6 Z653 6),Z3910,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1496 32),(R (R Z2222 u105 105) u123 123),Z2859⟩,⟨⟨Z858,(R Z3982 u84 84),Z858,Z858⟩,Z1705,(R Z2379 u112 112),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4006,Z942,Z942⟩,Z1748,Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3652,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1900 u69 69),Z2676⟩,⟨⟨Z528,Z3830,Z528,Z528⟩,⟨(R u28 Z1383 28),Z4167,(R u28 Z1383 28),(R u28 Z1383 28)⟩,(R u57 Z2070 57),Z2797⟩,⟨⟨(R u7 Z701 7),Z3934,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1538 32),Z2285,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3463,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1017,Z4023,Z1017,Z1017⟩,Z1780,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3708,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1186,Z4109,Z1186,Z1186⟩,(R u70 Z1940 70),Z2704⟩,⟨⟨Z596,Z3868,Z596,Z596⟩,Z1440,(R (R Z2143 u44 44) u58 58),Z2817⟩,⟨⟨(R u32 Z745 32),Z3950,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1583 u96 96),(R (R Z2328 u105 105) u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3521,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,(R Z4042 u84 84),Z1057,Z1057⟩,Z1827,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨(R u28 Z1272 28),Z4127,(R u28 Z1272 28),(R u28 Z1272 28)⟩,(R u7 Z1974 7),Z2753⟩,⟨⟨(R Z630 u69 69),Z3896,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2193 u44 44) u59 59),Z2841⟩,⟨⟨(R Z814 u49 49),Z3970,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u65 Z1670 65),Z2348,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3593,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z498,Z3789,Z498,Z498⟩,⟨Z1333,Z4151,Z1333,Z1333⟩,(R u48 Z2016 48),Z2771⟩,⟨⟨(R u70 Z667 70),Z3916,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2257,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z876,Z3986,Z876,Z876⟩,Z1716,(R u48 Z2384 48),Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨Z952,Z4010,Z952,Z952⟩,Z1754,Z2425⟩,⟨⟨Z368,Z3658,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1909 6),Z2684⟩,⟨⟨(R Z574 u92 92),Z3835,(R Z574 u92 92),(R Z574 u92 92)⟩,(R u32 (R u28 Z1387 28) 32),(R u57 Z2078 57),Z2804⟩,⟨⟨(R u71 Z714 71),Z3938,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,(R Z2299 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3488,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1031,Z4028,Z1031,Z1031⟩,Z1794,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z431,Z3716,Z431,Z431⟩,⟨(R (R Z1215 u84 84) u96 96),Z4113,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u70 Z1947 70),(R Z2723 u49 49)⟩,⟨⟨(R Z606 u5 5),Z3876,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1451 u61 61),Z2161,Z2821⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3956,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1589 32),(R u48 Z2332 48),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3540,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),(R Z4046 u84 84),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1833,(R u113 Z2570 113)⟩,⟨⟨Z468,Z3761,Z468,Z468⟩,⟨(R u28 Z1283 28),Z4131,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u71 Z1988 71),Z2757⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1484 32),Z2201,Z2849⟩,⟨⟨(R u65 Z830 65),Z3974,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u113 (R u65 Z1682 65) 113),Z2362,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3619,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1105,Z4065,Z1105,Z1105⟩,Z1864,(R u113 Z2621 113)⟩,⟨⟨Z506,Z3803,Z506,Z506⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),Z4155,(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,(R u48 Z2025 48),Z2781⟩,⟨⟨(R u70 Z674 70),Z3920,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,Z2264,(R u128 Z2890 128)⟩,⟨⟨(R Z894 u84 84),Z3992,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1727,(R u48 Z2388 48),Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462287 ok2462287)
