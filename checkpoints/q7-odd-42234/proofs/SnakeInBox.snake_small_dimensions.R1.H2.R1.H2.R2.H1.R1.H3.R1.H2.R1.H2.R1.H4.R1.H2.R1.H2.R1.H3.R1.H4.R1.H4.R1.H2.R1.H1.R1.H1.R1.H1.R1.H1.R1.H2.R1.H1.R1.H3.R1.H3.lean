import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2464787 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (lf 14698537163) (lf 62129454243941)) (node (node (lf 1187857) (lf 3506547) (lf 1187857) (lf 1187857)) (lf 7583703085) (lf 6107603027) (lf 16175194287)) (node (node (lf 100615985488019) (lf 1187847) (lf 100615985488019) (lf 100615985488019)) (lf 991257) (lf 122610379350171) (lf 69827243663455)) (node (node (lf 8117414157133615939732) (lf 16912621692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551866543) (lf 69825364451359) (lf 3227925))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 1342104577880981547) (lf 123159530176596) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14027432133) (lf 66528037642313)) (node (node (lf 5570224147) (lf 3473789) (lf 5570224147) (lf 5570224147)) (lf 3959840803) (lf 12544200348022960848916) (lf 141303419363505)) (node (node (lf 88520954929301) (lf 14228185172) (lf 88520954929301) (lf 88520954929301)) (lf 105015911211163) (lf 68725718605901) (lf 140203706269886)) (node (node (lf 14966595743) (lf 138548666662936) (lf 14966595743) (lf 14966595743)) (lf 401441) (lf 140202699612367) (lf 3178789))) (node (node (node (lf 630801) (lf 3490145) (lf 630801) (lf 630801)) (node (lf 11611234469) (lf 14630551642) (lf 11611234469) (lf 11611234469)) (lf 7449731143) (lf 130857723052202)) (node (node (lf 83417800140907063963435012) (lf 10201636888) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 1540278906820018198) (lf 25233924200)) (node (node (lf 102814874558611) (lf 16912539772) (lf 102814874558611) (lf 102814874558611)) (lf 8389107757) (lf 121510733455565) (lf 3187075)) (node (node (lf 1008894837821472912) (lf 100067638165556) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 55531042086981) (lf 12986944728738600452128) (lf 3391797))) (node (node (node (lf 385041) (lf 3309933) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 17046683748) (lf 4228243495) (lf 4228243495)) (lf 62128917192783) (lf 16980484269)) (node (node (lf 7822230220957885309060) (lf 14630821978) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691421721) (lf 136903762026649) (lf 68726792364093)) (node (node (lf 4093911069) (lf 14228267092) (lf 4093911069) (lf 4093911069)) (lf 1564735) (lf 9298154428528259072156) (lf 3227913)) (node (node (lf 88255274378863047984037892) (lf 117659958689846) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 98531217785703672605851654) (lf 9445746397715736690848) (lf 3391811)))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 14227767368) (lf 92919941079177) (lf 92919941079177)) (lf 5167996997) (lf 66528037642343)) (node (node (lf 663569) (lf 3408249) (lf 663569) (lf 663569)) (lf 132503030849709) (lf 5839151171) (lf 17114718383)) (node (node (lf 6715326495144419672198) (lf 10201653272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33539064487963) (lf 122060556427418) (lf 1720444884832075838)) (node (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (lf 860289795624386718) (lf 123710025195735) (lf 3211543))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (node (lf 102266259734699) (lf 136353669906516) (lf 102266259734699) (lf 102266259734699)) (lf 15906480325) (lf 16644964585)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 3557187605) (lf 119311307415701) (lf 141303419314353)) (node (node (lf 972865490711134356) (lf 14630838362) (lf 972865490711134356) (lf 972865490711134356)) (lf 103366643761306) (lf 53332555767837) (lf 141304358969585)) (node (node (lf 12819095703) (lf 102265856147496) (lf 12819095703) (lf 12819095703)) (lf 5570601027) (lf 9371954918371161194702) (lf 3211559))) (node (node (node (lf 630829) (lf 3424613) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 138553095848026) (lf 15906250925) (lf 15906250925)) (lf 14966989007) (lf 62129722662957)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 34638307680295) (lf 122060287959238) (lf 17181909208)) (node (node (lf 120407194820755) (lf 10201735192) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665325) (lf 139103053766813) (lf 3260675)) (node (node (lf 3422855203) (lf 117659824472116) (lf 3422855203) (lf 3422855203)) (lf 14228693124) (lf 141302345490653) (lf 3522871))) (node (node (node (lf 647215) (lf 3309935) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 17046683750) (lf 11879702695) (lf 11879702695)) (lf 62128917192777) (lf 1957999)) (node (node (lf 47832447000599) (lf 1089636) (lf 47832447000599) (lf 47832447000599)) (lf 991287) (lf 1117012018962530456) (lf 1711436585126035516)) (node (node (lf 6241624093) (lf 14630920282) (lf 6241624093) (lf 6241624093)) (lf 8523341883) (lf 53332690034767) (lf 3260685)) (node (node (lf 98967590576260) (lf 12214648886) (lf 98967590576260) (lf 98967590576260)) (lf 57729796874309) (lf 1603340847951945796) (lf 3195205)))) (node (node (node (node (lf 73733) (lf 3375445) (lf 73733) (lf 73733)) (node (lf 128104447385737) (lf 819272) (lf 128104447385737) (lf 128104447385737)) (lf 7315529805) (lf 66527500754985)) (node (node (lf 1712273) (lf 3506553) (lf 1712273) (lf 1712273)) (lf 1080961229026328720) (lf 102157552558725185994768402) (lf 13577312605488510992464)) (node (node (lf 1253401) (lf 12080701492) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665770) (lf 1810525) (lf 141304358887647)) (node (node (lf 6375596059) (lf 116558433779736) (lf 6375596059) (lf 6375596059)) (lf 1144019320927797406) (lf 123710025162959) (lf 3424537))) (node (node (node (lf 1630343) (lf 3277149) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 123159664394326) (lf 3288703013) (lf 3288703013)) (lf 5436465227) (lf 16040960203)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 3557072917) (lf 118761551593620) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 1106020) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 68725718556701) (lf 141304224751841)) (node (node (lf 1318945) (lf 119858042454056) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 9371954918370892693662) (lf 3195179))) (node (node (node (lf 1679505) (lf 3359079) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 131956428636256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16040714443) (lf 68726792429613)) (node (node (lf 117110136283283) (lf 12483338298) (lf 117110136283283) (lf 117110136283283)) (lf 104465886920854) (lf 123709622509781) (lf 8389615707)) (node (node (lf 981871590655615122) (lf 12080783412) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 139103322218701) (lf 3416479)) (node (node (lf 10699336765825203077155) (lf 12080431156) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 47833655337027) (lf 141302345490593) (lf 3440955))) (node (node (node (lf 1695889) (lf 3441009) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 132505178595533) (lf 69826572574799)) (node (node (lf 84022336846697872777953286) (lf 16107217008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 434217) (lf 51133398278171) (lf 139104127525053)) (node (node (lf 12684861595) (lf 1187940) (lf 12684861595) (lf 12684861595)) (lf 69823216705591) (lf 69825498701911) (lf 3211535)) (node (node (lf 56628540153895) (lf 139650191573046) (lf 56628540153895) (lf 56628540153895)) (lf 12101532526851584983048) (lf 61029942616135) (lf 3342663)))) (node (node (node (node (lf 1122437) (lf 3490133) (lf 1122437) (lf 1122437)) (node (lf 1044931881915941000) (lf 16912449608) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14027432139) (lf 62129454227497)) (node (node (lf 3422724115) (lf 3375485) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 46734814781461) (lf 13577312604388730732592)) (node (node (lf 2214797335) (lf 12483354682) (lf 2214797335) (lf 2214797335)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 140754603065566)) (node (node (lf 86441664369572614550798358) (lf 10201366552) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 516129) (lf 140202833862815) (lf 3277083))) (node (node (node (lf 684626317392527492) (lf 3375457) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234853) (lf 136353804124246) (lf 7315234853) (lf 7315234853)) (lf 5302214727) (lf 1958091)) (node (node (lf 29139004497941) (lf 1187845) (lf 29139004497941) (lf 29139004497941)) (lf 12617949348) (lf 52232641470535) (lf 1007667)) (node (node (lf 50031738707987) (lf 16107233392) (lf 50031738707987) (lf 50031738707987)) (lf 68723570860077) (lf 123709890978005) (lf 1157564759124345056)) (node (node (lf 6509830173) (lf 131952670539816) (lf 6509830173) (lf 6509830173)) (lf 55531042021443) (lf 53332689952801) (lf 3457325))) (node (node (node (lf 1679517) (lf 3506535) (lf 1679517) (lf 1679517)) (node (lf 7449485359) (lf 835684) (lf 7449485359) (lf 7449485359)) (lf 8781650092566125297862) (lf 16980517101)) (node (node (lf 117110136348821) (lf 14228168788) (lf 117110136348821) (lf 117110136348821)) (lf 104465886920854) (lf 123709622509721) (lf 8255135803)) (node (node (lf 1946378261) (lf 12483436602) (lf 1946378261) (lf 1946378261)) (lf 1135011022429913260) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 55528357437477) (lf 139650057355316) (lf 55528357437477) (lf 55528357437477)) (lf 56630687899719) (lf 9445746397716005191888) (lf 3408193))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 1080978823360118928) (lf 13503521126143398363182)) (node (node (lf 118207768879251) (lf 16912523388) (lf 118207768879251) (lf 118207768879251)) (lf 8120606761) (lf 104576584825608357357895706) (lf 1153060608667254972)) (node (node (lf 14832378013) (lf 16107315312) (lf 14832378013) (lf 14832378013)) (lf 69823216672799) (lf 52232909938767) (lf 3326223)) (node (node (lf 88858040197222780681601030) (lf 119859250413626) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1486230763086635074) (lf 1612345848116068390) (lf 3457353))))) (node (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (lf 119860593524939) (lf 66527500755045)) (node (node (lf 139273) (lf 3539315) (lf 139273) (lf 139273)) (lf 7583703081) (lf 5704933443) (lf 140203907735759)) (node (node (lf 118208171532435) (lf 1105937) (lf 118208171532435) (lf 118208171532435)) (lf 8120508441) (lf 121510733373595) (lf 69827243532351)) (node (node (lf 1302559) (lf 17046683665) (lf 1302559) (lf 1302559)) (lf 140200551866527) (lf 69825364418639) (lf 3277077))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 14227898452) (lf 11745468587) (lf 11745468587)) (lf 14832771277) (lf 62129453998121)) (node (node (lf 3422773267) (lf 3506557) (lf 3422773267) (lf 3422773267)) (lf 3959840787) (lf 1531274456545656852) (lf 141303419347177)) (node (node (lf 119307280507029) (lf 14362001415) (lf 119307280507029) (lf 119307280507029)) (lf 104466222637226) (lf 68725718605853) (lf 141304359002361)) (node (node (lf 10671579287) (lf 139648178307096) (lf 10671579287) (lf 10671579287)) (lf 1441185969645944864) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 368645) (lf 3514795) (lf 368645) (lf 368645)) (node (lf 12684992683) (lf 14630568026) (lf 12684992683) (lf 12684992683)) (lf 7449862223) (lf 1941613)) (node (node (lf 83418980732527781374738436) (lf 11274616837) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1499191) (lf 1540282755446259734) (lf 141303956185305)) (node (node (lf 120407060603027) (lf 17046683655) (lf 120407060603027) (lf 120407060603027)) (lf 8389107741) (lf 139103053766869) (lf 3195139)) (node (node (lf 1008894837687255184) (lf 102266661453876) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 97926090784102505085681668) (lf 1585320401457250336) (lf 3424565))) (node (node (node (lf 647185) (lf 3342701) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 16107044966) (lf 7449468967) (lf 7449468967)) (lf 53331750395977) (lf 139104396091597)) (node (node (lf 1237015) (lf 15033171973) (lf 1237015) (lf 1237015)) (lf 8120623157) (lf 136904298930329) (lf 1711436586065690716)) (node (node (lf 6241394717) (lf 14362001425) (lf 6241394717) (lf 6241394717)) (lf 4228341815) (lf 9298167940976408625308) (lf 3178765)) (node (node (lf 99517413531813) (lf 119858981978166) (lf 99517413531813) (lf 99517413531813)) (lf 13826056326) (lf 9445746396616225063072) (lf 3457347)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 14362001480) (lf 128104447402149) (lf 128104447402149)) (lf 7315497035) (lf 62129454243913)) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (lf 132503030849705) (lf 5839151123) (lf 1144046262788145326)) (node (node (lf 7895918115861830975622) (lf 11274616839) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 34638576115739) (lf 999920078253801626) (lf 1720444884831944766)) (node (node (lf 6375612447) (lf 100065759117336) (lf 6375612447) (lf 6375612447)) (lf 1144019321196298414) (lf 123710025195727) (lf 3227927))) (node (node (node (lf 1122439) (lf 3440987) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 138552693194836) (lf 1417261) (lf 1417261)) (lf 15906611405) (lf 16108036264)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 121510330671253) (lf 9445818464107210014928)) (node (node (lf 972861642219094152) (lf 15033171975) (lf 972861642219094152) (lf 972861642219094152)) (lf 104466155389082) (lf 68725987057741) (lf 141304358969569)) (node (node (lf 14966579351) (lf 11274879016) (lf 14966579351) (lf 14966579351)) (lf 5033746499) (lf 8265145767599913156766) (lf 3227943))) (node (node (node (lf 9887797121271134814212) (lf 3457381) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 139652607492186) (lf 12684992677) (lf 12684992677)) (lf 16040730831) (lf 68727060930637)) (node (node (lf 117108257235091) (lf 12214255621) (lf 117108257235091) (lf 117108257235091)) (lf 30239992635415) (lf 122060287959190) (lf 16712007896)) (node (node (lf 120409073901723) (lf 11274616849) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 123709890928845) (lf 3293443)) (node (node (lf 2886000675) (lf 119858847760436) (lf 2886000675) (lf 2886000675)) (lf 116561924366468) (lf 123710025179345) (lf 3178809))) (node (node (node (lf 9961593105864873607174) (lf 3342703) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 101553310987325458780586000) (lf 69826572574823)) (node (node (lf 47830836371475) (lf 835589) (lf 47830836371475) (lf 47830836371475)) (lf 3691323417) (lf 1117015867454570648) (lf 141304224653533)) (node (node (lf 85837127663781805736280084) (lf 15033171985) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523341879) (lf 69825498701915) (lf 3293453)) (node (node (lf 1368103) (lf 131953610063926) (lf 1368103) (lf 1368103)) (lf 12101532530700077023300) (lf 1603340847951945764) (lf 3342661)))) (node (node (node (node (lf 172037) (lf 3391829) (lf 172037) (lf 172037)) (node (lf 792726454291169416) (lf 835656) (lf 792726454291169416) (lf 792726454291169416)) (lf 6241755205) (lf 57731273269289)) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 1744981) (lf 13577312605488510992432)) (node (node (lf 18143619768341) (lf 12214255623) (lf 18143619768341) (lf 18143619768341)) (lf 94905178124558541550665754) (lf 53332555817045) (lf 141304358887615)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 516157) (lf 140202833862871) (lf 3162395))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (node (lf 4094042157) (lf 14362116182) (lf 4094042157) (lf 4094042157)) (lf 5436465223) (lf 1941707)) (node (node (lf 46730922074131) (lf 3539327) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 120960574849172) (lf 9445818464106941382832)) (node (node (lf 32437539397651) (lf 835591) (lf 32437539397651) (lf 32437539397651)) (lf 8389107771) (lf 105180088500219139439820828) (lf 141304224686305)) (node (node (lf 53328528793625) (lf 123156577386536) (lf 53328528793625) (lf 53328528793625)) (lf 46734143692867) (lf 9371950412022486253726) (lf 3244331))) (node (node (node (lf 1286277) (lf 3408231) (lf 1286277) (lf 1286277)) (node (lf 1433647) (lf 136354475212896) (lf 1433647) (lf 1433647)) (lf 14966972615) (lf 13429734148748914294828)) (node (node (lf 99516339658901) (lf 589829) (lf 99516339658901) (lf 99516339658901)) (lf 12752183462) (lf 136903762043093) (lf 8389615675)) (node (node (lf 981886983952629915) (lf 12214255633) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905971885) (lf 139103322218653) (lf 3449251)) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (lf 56629748359235) (lf 123709890961617) (lf 3506491))) (node (node (node (lf 1302663) (lf 3457393) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 139654620758136) (lf 12819226791) (lf 12819226791)) (lf 132506252353743) (lf 69826572574767)) (node (node (lf 84023517438318590189256710) (lf 16643981317) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 434201) (lf 104576584825608357357961290) (lf 140754468831452)) (node (node (lf 14832345243) (lf 835601) (lf 14832345243) (lf 14832345243)) (lf 69823216705583) (lf 53332690001951) (lf 3244303)) (node (node (lf 56628003266595) (lf 12482838586) (lf 56628003266595) (lf 56628003266595)) (lf 12101532530700077023240) (lf 1612349146718330950) (lf 3375433)))) (node (node (node (node (lf 1220741) (lf 3359063) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 17046683720) (lf 1400875) (lf 1400875)) (lf 13758980293) (lf 66527500738633)) (node (node (lf 5570207763) (lf 3391869) (lf 5570207763) (lf 5570207763)) (lf 3959873587) (lf 1531274456545771588) (lf 132507192107241)) (node (node (lf 1677910025) (lf 589831) (lf 1677910025) (lf 1677910025)) (lf 105016045559979) (lf 51133398294605) (lf 140754603065534)) (node (node (lf 10805829787) (lf 10201382936) (lf 10805829787) (lf 10805829787)) (lf 4228259873) (lf 122610245099727) (lf 3490077))) (node (node (node (lf 756683911430455428) (lf 3408225) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315365933) (lf 138552827412566) (lf 7315365933) (lf 7315365933)) (lf 6375989323) (lf 1958059)) (node (node (lf 46731190542357) (lf 1089553) (lf 46731190542357) (lf 46731190542357)) (lf 12617949332) (lf 52232641372183) (lf 679987)) (node (node (lf 10404224882845128286226) (lf 16643981319) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723570860061) (lf 123709890977997) (lf 1157564758855909600)) (node (node (lf 6509830169) (lf 136350717116456) (lf 6509830169) (lf 6509830169)) (lf 46734412161093) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 1679533) (lf 3178861) (lf 1679533) (lf 1679533)) (node (lf 3154468903) (lf 16107044964) (lf 3154468903) (lf 3154468903)) (lf 1712209) (lf 16175177933)) (node (node (lf 6641530511650192507012) (lf 14362001413) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 104465886920854) (lf 136903762043033) (lf 13946306041455445753914)) (node (node (lf 4093878299) (lf 589841) (lf 4093878299) (lf 4093878299)) (lf 1135011022429913244) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 55528894308389) (lf 102266795671606) (lf 55528894308389) (lf 55528894308389)) (lf 56630687883331) (lf 8302034753247350751392) (lf 3522881))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 1080987069898670224) (lf 13503584176538181550126)) (node (node (lf 100615985504407) (lf 17046683653) (lf 100615985504407) (lf 100615985504407)) (lf 8120606745) (lf 104576584816600607743361050) (lf 139104060407996)) (node (node (lf 12684861589) (lf 16643981329) (lf 12684861589) (lf 12684861589)) (lf 105015911309487) (lf 69825364451415) (lf 3522835)) (node (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (lf 1486237360290627659) (lf 13208364209916567142438) (lf 3490121))))) (node (node (node (node (node (lf 548899) (lf 3342667) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 138550948364346) (lf 26940786647049) (lf 26940786647049)) (lf 1679437) (lf 57731273498697)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (lf 91882494582086001678942224) (lf 5704933395) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 1187975) (lf 118209782145171) (lf 118209782145171)) (lf 11511308763640348606488) (lf 122610245001371) (lf 69826438225983)) (node (node (lf 2214846491) (lf 17046839422) (lf 2214846491) (lf 2214846491)) (lf 140200551833775) (lf 69825364418591) (lf 3326229))) (node (node (node (lf 188423) (lf 3539287) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 14227914836) (lf 12550774955) (lf 12550774955)) (lf 15906513101) (lf 66527500509225)) (node (node (lf 5570256915) (lf 3539325) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 121510599237829) (lf 132507057856721)) (node (node (lf 119307280507017) (lf 14362402902) (lf 119307280507017) (lf 119307280507017)) (lf 104466222637210) (lf 53332555767885) (lf 141304359002353)) (node (node (lf 12819095707) (lf 98967321215016) (lf 12819095707) (lf 12819095707)) (lf 4765294659) (lf 140202699579599) (lf 3309861))) (node (node (node (lf 368669) (lf 3375461) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 131956025983066) (lf 11879686309) (lf 11879686309)) (lf 14027448523) (lf 68727060930661)) (node (node (lf 83418980840616371454885892) (lf 11275378728) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228309015) (lf 12617996332616565440534) (lf 140754200363224)) (node (node (lf 120409073885339) (lf 17046757502) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810925) (lf 121510733455517) (lf 3219847)) (node (node (lf 2617548835) (lf 12080185396) (lf 2617548835) (lf 2617548835)) (lf 97926681079912863791333380) (lf 1585320401323032608) (lf 3522869))) (node (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 16643981414) (lf 7449600047) (lf 7449600047)) (lf 62127843418185) (lf 139104396091565)) (node (node (lf 47830433718291) (lf 15033475168) (lf 47830433718291) (lf 47830433718291)) (lf 450601) (lf 1117015867454570708) (lf 1711436586065690684)) (node (node (lf 4093878293) (lf 14362484822) (lf 4093878293) (lf 4093878293)) (lf 4228341807) (lf 1826911) (lf 3195149)) (node (node (lf 94569275629700) (lf 123157516910646) (lf 94569275629700) (lf 94569275629700)) (lf 14362927238) (lf 59930430971941) (lf 3490115)))) (node (node (node (node (lf 9798992004) (lf 3277139) (lf 9798992004) (lf 9798992004)) (node (lf 128104447402121) (lf 14630469704) (lf 128104447402121) (lf 128104447402121)) (lf 5436448837) (lf 62129454243881)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 6107586627) (lf 1974385)) (node (node (lf 7896026205551489900678) (lf 11275395112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 32439015923739) (lf 120960977551514) (lf 1720444884026638398)) (node (node (lf 2080595991) (lf 102264782405656) (lf 2080595991) (lf 2080595991)) (lf 1144019321196298398) (lf 140202833862875) (lf 3277079))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 139652204838996) (lf 3020251173) (lf 3020251173)) (lf 8707854109071898132676) (lf 16644907176)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 120960776315076) (lf 9445818464107210014896)) (node (node (lf 972865490711134344) (lf 15033491552) (lf 972865490711134344) (lf 972865490711134344)) (lf 1548349) (lf 68725987057693) (lf 141304358904033)) (node (node (lf 14966841503) (lf 116559507521576) (lf 14966841503) (lf 14966841503)) (lf 5570617411) (lf 9371954918371161194654) (lf 3309863))) (node (node (node (lf 1286289) (lf 3506533) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 15033204832) (lf 15906218149) (lf 15906218149)) (lf 13893198023) (lf 68727060930605)) (node (node (lf 99516339626131) (lf 12214902838) (lf 99516339626131) (lf 99516339626131)) (lf 11437260579116744491030) (lf 118761685827734) (lf 140754200363224)) (node (node (lf 120409073868947) (lf 11275477032) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 139103322218709) (lf 3326211)) (node (node (lf 3422871587) (lf 123157382692916) (lf 3422871587) (lf 3422871587)) (lf 116561924366468) (lf 141302345490649) (lf 3359035))) (node (node (node (lf 1302673) (lf 3375473) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 101553901283135817486237712) (lf 62129856897103)) (node (node (lf 47832446984211) (lf 1089638) (lf 47832446984211) (lf 47832446984211)) (lf 8120623145) (lf 1117015867454554264) (lf 141304224653501)) (node (node (lf 10805813403) (lf 15033573472) (lf 10805813403) (lf 10805813403)) (lf 8523341871) (lf 53332690034719) (lf 3326221)) (node (node (lf 56627600613411) (lf 136351656640566) (lf 56627600613411) (lf 56627600613411)) (lf 12101424440460528091144) (lf 1603338648727093284) (lf 3211591)))) (node (node (node (node (lf 303109) (lf 3424597) (lf 303109) (lf 303109)) (node (lf 1044928033423917192) (lf 16107044936) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7315497029) (lf 66528037642341)) (node (node (lf 1543675923) (lf 3195259) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 51132995625029) (lf 13577312605488510795824)) (node (node (lf 13745439023113) (lf 12214919222) (lf 13745439023113) (lf 13745439023113)) (lf 94905178124558541550600218) (lf 53332555817037) (lf 141304358756543)) (node (node (lf 6375596055) (lf 119856968712216) (lf 6375596055) (lf 6375596055)) (lf 4228358193) (lf 123710025162911) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315267629) (lf 14362132566) (lf 7315267629) (lf 7315267629)) (lf 6376005711) (lf 1941675)) (node (node (lf 46731190509587) (lf 1105925) (lf 46731190509587) (lf 46731190509587)) (lf 11363464594523139899412) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 50031738724379) (lf 1106022) (lf 50031738724379) (lf 50031738724379)) (lf 33539064504349) (lf 105181121531399715726917660) (lf 141303956250849)) (node (node (lf 6509830175) (lf 11275108392) (lf 6509830175) (lf 6509830175)) (lf 55530236715075) (lf 1843297) (lf 3309867))) (node (node (node (lf 1417349) (lf 3424615) (lf 1417349) (lf 1417349)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 16040714439) (lf 13429788193594314162220)) (node (node (lf 117108525703317) (lf 1089608) (lf 117108525703317) (lf 117108525703317)) (lf 12752183446) (lf 119311441764505) (lf 8523833435)) (node (node (lf 1286173) (lf 12215001142) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 139103053717709) (lf 3482023)) (node (node (lf 55528088969251) (lf 136351522422836) (lf 55528088969251) (lf 55528088969251)) (lf 47834058006599) (lf 141302345474265) (lf 3522875))) (node (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 139654889193596) (lf 16040452263) (lf 16040452263)) (lf 132506252353741) (lf 69826438291535)) (node (node (lf 87421443301523) (lf 16644087928) (lf 87421443301523) (lf 87421443301523)) (lf 991285) (lf 104575551798932480008470554) (lf 140754468831420)) (node (node (lf 10805813397) (lf 1187942) (lf 10805813397) (lf 10805813397)) (lf 69823216705567) (lf 69825498701903) (lf 3260687)) (node (node (lf 56628540137507) (lf 116560715481146) (lf 56628540137507) (lf 56628540137507)) (lf 12101532530700077006856) (lf 1612349146718330918) (lf 3408201)))) (node (node (node (node (lf 1351813) (lf 3408215) (lf 1351813) (lf 1351813)) (node (lf 32438747504683) (lf 117661971955796) (lf 32438747504683) (lf 32438747504683)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 1531274456545771540) (lf 141303419363561)) (node (node (lf 18143619751945) (lf 1105992) (lf 18143619751945) (lf 18143619751945)) (lf 105016045559963) (lf 68725718605909) (lf 140754602934462)) (node (node (lf 10805829783) (lf 131951596797976) (lf 10805829783) (lf 10805829783)) (lf 499761) (lf 140202699612375) (lf 3522847))) (node (node (node (lf 237585) (lf 3440993) (lf 237585) (lf 237585)) (node (lf 90673421238059478307651620) (lf 139652339056726) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7449731147) (lf 16040681643)) (node (node (lf 46732801155093) (lf 1187973) (lf 46732801155093) (lf 46732801155093)) (lf 12148048020) (lf 1540282755446358086) (lf 203417839091762)) (node (node (lf 10404368998033204142098) (lf 16644104312) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094074925) (lf 139103322218715) (lf 1157563659344281824)) (node (node (lf 725166411895472272) (lf 138549740404776) (lf 725166411895472272) (lf 725166411895472272)) (lf 55530505183301) (lf 1585320401457348688) (lf 3211569))) (node (node (node (lf 918828892453732484) (lf 3195245) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243499) (lf 16643981412) (lf 4228243499) (lf 4228243499)) (lf 53331750412361) (lf 16175177901)) (node (node (lf 7822122132367603810436) (lf 14362386518) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 450613) (lf 136904298930389) (lf 2072701)) (node (node (lf 6241361947) (lf 1187912) (lf 6241361947) (lf 6241361947)) (lf 1135011022429847708) (lf 9298167940976811344028) (lf 3178761)) (node (node (lf 55528894341157) (lf 12214403126) (lf 55528894341157) (lf 55528894341157)) (lf 56630687948871) (lf 9445746397716005191840) (lf 3547567))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 7583703087) (lf 1080987069898653840) (lf 17114734831)) (node (node (lf 118208171548823) (lf 17046741118) (lf 118208171548823) (lf 118208171548823)) (lf 335897) (lf 104576584825607806998102042) (lf 1153060608667254972)) (node (node (lf 14832345237) (lf 16644186232) (lf 14832345237) (lf 14832345237)) (lf 105015911309471) (lf 52232909938719) (lf 3178773)) (node (node (lf 95668787273862) (lf 12483067962) (lf 95668787273862) (lf 95668787273862)) (lf 13893214411) (lf 1612349146650951718) (lf 3162443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178833) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 5436448843) (lf 57731273498665)) (node (node (lf 401425) (lf 3375481) (lf 401425) (lf 401425)) (lf 97318524526761) (lf 6107619411) (lf 17114718415)) (node (node (lf 118209782210711) (lf 10200743943) (lf 118209782210711) (lf 118209782210711)) (lf 1531963) (lf 122060556427466) (lf 1720444884832075870)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 140200551833759) (lf 105784551419033653416149022) (lf 3162391))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 131955623329876) (lf 12550791339) (lf 12550791339)) (lf 14832738501) (lf 136905372803241)) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187621) (lf 121510599237781) (lf 141303419314385)) (node (node (lf 720660063086346376) (lf 14630469639) (lf 720660063086346376) (lf 720660063086346376)) (lf 855787295844155546) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (lf 5033730115) (lf 140202699579551) (lf 3162407))) (node (node (node (lf 630813) (lf 3391845) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 136354072559706) (lf 12685025453) (lf 12685025453)) (lf 14027448519) (lf 62129722662989)) (node (node (lf 86321931657363) (lf 12080021509) (lf 86321931657363) (lf 86321931657363)) (lf 3691307031) (lf 122610110881943) (lf 17181909224)) (node (node (lf 102815008776339) (lf 10200743953) (lf 102815008776339) (lf 102815008776339)) (lf 68723570810909) (lf 139103053766861) (lf 3227907)) (node (node (lf 2885984291) (lf 116560312827956) (lf 2885984291) (lf 2885984291)) (lf 13691822212) (lf 123710025212121) (lf 3424567))) (node (node (node (lf 647199) (lf 3285391) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 16912449638) (lf 11879702699) (lf 11879702699)) (lf 62128917192781) (lf 1135039063399170220)) (node (node (lf 47830836387863) (lf 819205) (lf 47830836387863) (lf 47830836387863)) (lf 450585) (lf 1008925627905638552) (lf 1711436586065559612)) (node (node (lf 6241361941) (lf 14630469649) (lf 6241361941) (lf 6241361941)) (lf 4228341791) (lf 53332690034775) (lf 3244301)) (node (node (lf 98967322140804) (lf 12214632502) (lf 98967322140804) (lf 98967322140804)) (lf 44535120453701) (lf 59930162274341) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 15033172040) (lf 128104984289445) (lf 128104984289445)) (lf 6241787981) (lf 66527500755017)) (node (node (lf 1450129) (lf 3473785) (lf 1450129) (lf 1450129)) (lf 797232803100295312) (lf 6107586579) (lf 62129856946257)) (node (node (lf 7896026205551422750854) (lf 12080021511) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 94902964506261946789871642) (lf 122060489179290) (lf 14093884496544365527102)) (node (node (lf 4228112411) (lf 10201137176) (lf 4228112411) (lf 4228112411)) (lf 1144019321196232862) (lf 123710025195679) (lf 3326231))) (node (node (node (lf 1368199) (lf 3178845) (lf 1368199) (lf 1368199)) (node (lf 7315234859) (lf 119861129461846) (lf 7315234859) (lf 7315234859)) (lf 1695823) (lf 1958125)) (node (node (lf 84672462880915) (lf 3473791) (lf 84672462880915) (lf 84672462880915)) (lf 29140480991253) (lf 120960776315028) (lf 8892402629997261095088)) (node (node (lf 972865490711117960) (lf 819207) (lf 972865490711117960) (lf 972865490711117960)) (lf 4094124085) (lf 68725718556749) (lf 141304224751857)) (node (node (lf 8191210140627843104918) (lf 117659019165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11880072519325024026691) (lf 9371954918371161129118) (lf 3162411))) (node (node (node (lf 1417361) (lf 3539301) (lf 1417361) (lf 1417361)) (node (lf 15906349229) (lf 15033221216) (lf 15906349229) (lf 15906349229)) (lf 14966972619) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 12482723845) (lf 117108525670547) (lf 117108525670547)) (lf 105015642742935) (lf 122060220711062) (lf 8523849851)) (node (node (lf 837756402579759250) (lf 12080021521) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 123709890928797) (lf 3350935)) (node (node (lf 3422904355) (lf 12080414772) (lf 3422904355) (lf 3422904355)) (lf 1630279) (lf 141302345490641) (lf 3391803))) (node (node (node (lf 1433745) (lf 3408241) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 101553901350691461298487312) (lf 62129856897071)) (node (node (lf 47832447049751) (lf 16107044869) (lf 47832447049751) (lf 47832447049751)) (lf 8120623129) (lf 1794139) (lf 141304224522429)) (node (node (lf 10537361557) (lf 819217) (lf 10537361557) (lf 10537361557)) (lf 8523341855) (lf 53332690001999) (lf 3162383)) (node (node (lf 56628003282983) (lf 138550679928886) (lf 56628003282983) (lf 56628003282983)) (lf 99135754491495030974873608) (lf 13134568226422339960868) (lf 3227975)))) (node (node (node (node (lf 565253) (lf 3473749) (lf 565253) (lf 565253)) (node (lf 1044931881915957384) (lf 16643981384) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 7315628109) (lf 62129454227529)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 51132995624981) (lf 13577312605488242360368)) (node (node (lf 18143619768329) (lf 12482723847) (lf 18143619768329) (lf 18143619768329)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 140203773386943)) (node (node (lf 6375858207) (lf 123155503644696) (lf 6375858207) (lf 6375858207)) (lf 4228358177) (lf 140202833862863) (lf 3244315))) (node (node (node (lf 79790579942186610048679940) (lf 3342687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094009381) (lf 131955757547606) (lf 4094009381) (lf 4094009381)) (lf 7449747535) (lf 15906463915)) (node (node (lf 46732801122323) (lf 1089543) (lf 46732801122323) (lf 46732801122323)) (lf 103915996881045) (lf 1761367) (lf 1007699)) (node (node (lf 50031738740763) (lf 16107044871) (lf 50031738740763) (lf 50031738740763)) (lf 68723570860085) (lf 105181121517887267174711324) (lf 1157564759124410592)) (node (node (lf 53328528777241) (lf 11275124776) (lf 53328528777241) (lf 53328528777241)) (lf 55530505150531) (lf 53332690051153) (lf 3440941))) (node (node (node (lf 1417373) (lf 3457383) (lf 1417373) (lf 1417373)) (node (lf 4228259887) (lf 139653010145376) (lf 4228259887) (lf 4228259887)) (lf 16040845519) (lf 13429788191944442740780)) (node (node (lf 117110136316053) (lf 14227767301) (lf 117110136316053) (lf 117110136316053)) (lf 12282282134) (lf 136904298930391) (lf 8523833403)) (node (node (lf 2214830107) (lf 12482723857) (lf 2214830107) (lf 2214830107)) (lf 851282596235411612) (lf 139103053717661) (lf 3514795)) (node (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 56630151028807) (lf 141302345474209) (lf 3350935))) (node (node (node (lf 1695879) (lf 3506545) (lf 1695879) (lf 1695879)) (lf 16040583343) (lf 1008921229322190992) (lf 69826438291503)) (node (node (lf 100615582834835) (lf 16912449541) (lf 100615582834835) (lf 100615582834835)) (lf 3557105689) (lf 104576584825608357357961242) (lf 140754468700348)) (node (node (lf 12684894365) (lf 16107044881) (lf 12684894365) (lf 12684894365)) (lf 69823216672815) (lf 69825498701855) (lf 3293455)) (node (node (lf 56628540203047) (lf 117660227125306) (lf 56628540203047) (lf 56628540203047)) (lf 1663051) (lf 13208364209916567142438) (lf 3424585)))) (node (node (node (node (lf 1613957) (lf 3424599) (lf 1613957) (lf 1613957)) (node (lf 1342097980676988962) (lf 119860995244116) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 3422740499) (lf 3441021) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 1531270608053633044) (lf 132507192074449)) (node (node (lf 10330320810210796666888) (lf 14227767303) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103916399583387) (lf 51133398294557) (lf 1153061708313116862)) (node (node (lf 12819112095) (lf 136349643374616) (lf 12819112095) (lf 12819112095)) (lf 499745) (lf 122610245099679) (lf 3424547))) (node (node (node (lf 368657) (lf 3473761) (lf 368657) (lf 368657)) (node (lf 11879686315) (lf 123159932829786) (lf 11879686315) (lf 11879686315)) (lf 6375989319) (lf 1663147)) (node (node (lf 46732801187861) (lf 10200743941) (lf 46732801187861) (lf 46732801187861)) (lf 103366241058964) (lf 1540282755446358038) (lf 2039929)) (node (node (lf 87421711769747) (lf 16912449543) (lf 87421711769747) (lf 87421711769747)) (lf 8389107765) (lf 123709890977949) (lf 3162371)) (node (node (lf 1008894837821505680) (lf 139649252048936) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 55531042054213) (lf 1585320401457348640) (lf 3309873))) (node (node (node (lf 253969) (lf 3244397) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 16912449636) (lf 7449468971) (lf 7449468971)) (lf 62127843434569) (lf 16980484301)) (node (node (lf 7822230220957683957892) (lf 14630469637) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421737) (lf 123709622493337) (lf 68727731888189)) (node (node (lf 2214830101) (lf 14227767313) (lf 2214830101) (lf 2214830101)) (lf 1135011022027194524) (lf 9298167940976811278492) (lf 3211529)) (node (node (lf 88253503491431971867082756) (lf 116560447045686) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 98530627489893313900199942) (lf 9445746397716005126304) (lf 3359043))) (node (node (node (lf 927837191354318982) (lf 3473779) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 5839167571) (lf 16175194319)) (node (node (lf 118209782161559) (lf 139271) (lf 118209782161559) (lf 118209782161559)) (lf 991273) (lf 122610379350219) (lf 2089087)) (node (node (lf 14832607389) (lf 16912449553) (lf 14832607389) (lf 14832607389)) (lf 140200551866551) (lf 69825364451407) (lf 3195157)) (node (node (lf 100067236438150) (lf 12483084346) (lf 100067236438150) (lf 100067236438150)) (lf 14698520779) (lf 1908841) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2464787 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e9c4654bcd9796135c47184d311ae234c5cc88fb0d860b9c17982fd1196231c46182d7179a23aa5ccc01700261c8c39488f711de149c5cc4b97972e128a5e7c813113a20ea5e6c01700262cc4477872f11ee149c2518811102620543ad87510ea6229c41d889f0e12171437386e30cd2116c19686430d5e081c15c4b31802e0044234860b16612f2e45c88b505ce0bf446588c305aa0b5c0fd84cd0996114c0d6807e979315942e14bc7869a1bea5e2c14d06552f0e33a870697831c2c5dfcb2d10892ef659d8b0a977715d43864bb9860223ca5dbc017002a17b25c5c66317152ec600b801105ae1b1c47585ff11a62c665d883d9163221625daca9b10292ece33585f2976317fc0f588eb11a62ebe1ec85f8975b19ac30085f497570dfc1924ba98ae21c2a5d3c36105a92e9617988c6974716fc5d0c707173f2cb441c4b4b8e362d2c38e4b9d88620fe25cdc27300fd2e662518469172f20542e28b958ea620f240cc8190dce1d5c4514ad995b2229a5c9c4370e0d1f0644e87c0972316242654b8f8fea2e3644e88469717199402e4b898cd61c225c3c75311151e4e4498792970b06b41c84b838e16110c3844795912e1e525c0c6450c0217aa5bfc4bd08821c1a5bec75b114e1c2a5bdc6d30d9e233c1bf88fa96f30d341924b77802e004c5b74b7587b223aa5b9c59716e31a1c38c4b6f88fe127a5b6c3330dcd2dae2cd8b698802143a5b3c52709452d962b2870696c71b9c5b0c88916bf227444d4b5d89a61b2a5adc4d30d912c4600b801316212d6639a87090cd623ba5abc5650e152d562b5870a96a713442c984ca96a3167c2674b4f8cfa1c625a6c5390a111f163ac87c49697169c342807e96931d6c4538708968f127c5a2c75710312d0e23483f50fea1d4442385ec96831cc43644b3f802e005400885ed108e1d443fa83f1079e133259ec5ed1677127c59cc84b166f21d440b4b358fea2cce44e8812966319ac1fa8709165a1fca597c887165b22a44534b2b8be62ca65868886964f222c4468870964b16742674b238a2e1b9a590c3d70be52c7e3fc8875111d2c76395873111f61b3c47b47ab910a1eaa3e6c75b0f992c6e45c88b506fa0dec03f4b1987e21fee3ab87fa962f0f7425e84430be52c5640f888d11591fbe44287ee96270f641f84b118902127a587c7350d892c36454885096170efc2f64b098e562c1e27186c895f7107457d4b0589a6132a580c45516012c0e0e982be960309dc03f4aff8e521c6257ec41f0a192bee20f86f295f31a0c57bc7250e312bd6423889d11112bce07780ed15452bc64cb80bd13992bbe43a885695db02c424e4ac18706169c390492d958218fc4964aeb82fe0c9256dc14d0a112b464478acd8bd22b263aa884a958f1adc562c3bf09352b0e56c881a925b24b44728ac3158e295c36a8ac4958f2b0c49688e5158e29543688ac5958a28fa563cac115922b445618ac112da23940b9832115622b24496800d0dea02b43918a5305d22b6a561cac315822b24563850f147e1b5452b86d114aa2b4456686eb0e312b365618ac9158e143c51f86d514ae1b4452a86f50e461c845668a52958724b44b68ac9158e143c51f86d514ae2b0c1c1832495a318d437d4ac795922b041138225158e28fc36a86d114ae2b4452a4ae993ca2b9e16e89cc95a318d437a871506492b1e4b6892d11ca14345738a570d9e2954563854900b92b26560822712da24b418f8ad114ae2b2452a86d1147e143c573c5a30b4201fa564cad114ae2b0418d834d139a2b243918ae58c761c6a571c67d0e352b863a1800695bf02dc24e4add85ba2b6e16a89e495b31d6c4084abb800e077455d4ad195820c7c112896d11ca1b3c36a8a55147e0d4456b4ac78a8e1432560c96d11ca2b041948ac715a2295c36786d514aa28fc1a8834f15af143456ac54700b92b465638ac106520cac4b6892d11ca0e0c1c08ac300fe19045698a550da228fc2d0850e958f2b04194832b12da24b44728ac714ae0e0c1c0807f07fa10045684ad386a22ac2568ca3f0da229541a8834f00b92b1e3678a5506a22b1a560c92d11ca2b04562c14d00192b06568817112da239451f8ac50da22b02568c96d11ca2b3c0a68141147e0c8c36a86d114ae29541bf8ab113ca1bd439182e914a52b3e49688e500192b361bf8acb85d22792562ca3f0da22954562896d11ca05c41a7834d00ba273420e8a3f0da2295436a8a570de61c8c564c2f514a52b1e4b688e50d9e1b5452a8a3f069e0ffc02e4ac592da24b44728641001a05340a38a3f0daa295c561c6890d0e01fa3b8c7710ecb012c3a2876495832ac452a473f8e7e001a55fc0bf157b001c55dc04b0e7e224c3b14ab98c2a17aa55acab50edd2ade3fe8ab59126201a559c8510be52ac6330865f00b92abe2008aad8b42141a555c3710e112aa63228aa7867e1b92552c3bf141d2a8e0fa81f71543001c0358743112e1dc254fc77100d52a763718a9b8ea6227a54cc12d12912a465488a50952f0f3c2fc4a9581fe1332549c0d109612a463608621141d2a3e06b84b0951b0ba44f54a8b8c121b02544c0d705792a1e4e8860913a52a1617f89a695072524540c2e712a929fe15c8a7d85d20bd44e04a7b94f22974532860114d529e653c8a590c12296a53cc6030c2a298a53bc01b015605bc0a7806d00b9) (ReplayFast.packedGroup 6 0x32f64ae8b958c4232d45ca86c0997732d44ae4cb9990a252265bc1f10be932d623485bc994f171c2e48ca718e51f1e44687c6996722b4658c88d10a932be4588b45093532b636a887990f21af2655c66b12e9329e64b85c7194e327a654c75b114e2f9a653c08d01160c044a48ca581fe04b2651c04d117a03fc08280dc9943325c028804d0ac616242b04c9f85d2255264ec3d908d212f440d875b107216f23abcc4b0eae21da64bc5650a22325a64dc81d113a21ea64cc1f112992ec65d88812992f25d44b0896512e23256561895c99270bf44a64ac388fe0f641df84bd1586126a648c7230c0231bc4bc4c8f8d8225d4301897095330234045830115312e565ca888a991b0cb43734bdf97be3182645c0e9037612fc644c81b0eb620e42df4c8790261d4441d8c85837616fa641c7230d91320617a895098ff126c4ae8c7d877e25c263dc08d011601b4482812f021531e65ee888698ef0c044a44c7581d212fa639c6c912f931c640880e90eb6206c25f4c6f8122023c33e8c6d8cb21ac2635c2830d2531a61b082d512a9319e2c685de98cb11fc24d4c638cd21c62630c47f0939317e5f985ea98b301440268c5898bb14f437b4c5b83762f2a62cc4a70ab5315e1b48b5498ab1c9437a47db8e4a1bca3acc7590fb5314e2b8870698a3136c17e894895372a6c4244c4f92da31362348690989711a434c4c49811e022c10c4c478c061b02622c3bd0bd1310e244873e98831ccc3794c3f876212ca61ec52712d930ee2948c398906121455e4c378e5e1b1a61ac0b1057930ce48088b9010202cc05d8abc9863134c4ae83bf12c12b8600387a90e87225c3a147458e8a0ee45704c2f83721dc63b8806a985b03a42604c2b87b211a4348886d156722a45594c2988fe25925b7c0bd16dd309e0dd85c2984b07ac2fa47638ec6012a611c1db161530862ce8964983315942b58c18953b2a744454c1f817a127260ec61b18370efc2f44c198a0e25a259dc2990e7d1d0659d85e88e7f1d0439f4c1787b212f260ac891168a1272609c33f0dcd30461df85e91672126a434c06b0cf21ddc41a886886b7224c3fe435986b6015c1ac4c0f8dee1bd42ab8b8a981b1b3c37388990eb6229c5554c0b95f6100a604ca4d09ae28ca603ca0f09ae282a1e5c42707952ff65fe8c07135618645084c078c46185c4da4c05811a02444b2896d09ae1782601ca330c0228d2600c02d0062133c4924bfd97fa296a5ffca3d09a628b25feca150c3e26e25fdcbfb1426187c4db4bfb8c0a181c4d54ad58a922b525acc4d509992cde08c8b3716b12fe62b28be697ef1b543854bf395ea1b025edc6d517cd2ec63a8883b0b7d2dd644486c0966f0464475860311cd1fe63fc8b37093d2d9e4568b43970e1b0259fc8750ff12c762b385be96330dc45d44755802e00443078b1289772ccc4444119823222fc4798bf311e62cfc58e88e3002e00540088755118e0bc446184bb0bfe189c47388d3168623ba3aac0e309761d5458c88da8eab2cfc25d86b7002e004c5b388d70eaa127a5b3cb3f11e6046445f80e311722ec45b388fa897723cc59f86b7023222fc00b80130d96138427184db11ae234c47188db093e20443ad881b097623ec2b88b75097912ee59f86b7002e004c08c88bf11e6138446b849f10261d443fa84db11b6138c47188d300221c8c39488f711de2f6c23484bb07d92cfe4798b3f023222fc5f9c6c717e61b225fac1eb05ad2fce27084db11ae236c3aa8b7697e32cb444c4bd989b61b2a59fc8f3167e2f640718b1997e22c644654bf18bfe0b1c47388eb11a60f645db8bd70bf12cfe46d88f317b21b0c2ff80e311ce2cfc4694bd9823222fc36584db17b2236a3aac8170eaa212c5dc4bef8cfa2bfa5f6c75b114e2ea25f5c57117cd2fa619f8b2297cf0dac3854be58ae22ea45f1cb1509792f86446881e97bf2b0c25e4bdd9152206a5edc4e111ae234c5bb852708d220545ca85bc97b3046445f801700222f6447d8b090e461ca447188f711de1b2c27088d711a62ddc293846910261d443fa883b07da12ec2de4bd9823222fc0718bd90d96138427188d711c62ddc56c8ba897b30d841b582d511952f5e5868844977317fc58d4bb19612136c06b8b05025212bc2d38179037d2e960d8812c823304645dc4b938cb21bca5bdc3d90be52d9e45a800f0dae1b5446788df001a03440a680ae96b31b044448751108e2c6e5db88e695af10d45c94837802e004c5b34779906e1d3e035874f0ef10466071811901d2232c5ac8bb1174a22e445a800f05aa2dec47b872311f61b5c36a88cf11be0d3458d840105760ae417e800d1186053406681e315ad2d6608c80e91196038c5ac8bb097ab0d845d44bcd866e0c4a5e5c4690b852d665e582d505ae07ac1b088eb179a238c39584dd11f6235c5ac8ad916ed2f361b088d307b22f343ad8851114e2ea447d85f90e52182c4774bcd802e00443f983f10c0a239a5e5c6cb16330b5c2ff80170022234c58c88ea9733214445487f2971f121c2b384f68233038c46d8bcd02322e3c17388cb116a003c5e584d709a6238c46b88d317320b5447d86d70daa233c46f8b1b001a166c5e9c40117a305342874bcd91b6038c08c8bcd171f1b2446984d711c6005c00882fd11861b1c2ff862711de239c2348bb7171e0fd25e6c2e7179a)) (q (ReplayFast.packedGroup 6 0x15344b083011292257465c86c11112221c44e88a91026206c63084bf0162038c09347fd91261ff41fc4c5992d20234045804d00a225b42ad855f18b2323c0938cca99ef19a46364ccb92da171c2888cf712fa134c4ae8965090e159c69689850daa34cc3978091011e25d41ec84bd1046210c4588c6d19962612699c567090e25e423485bd107a223440f8d31897a34be1ec89749a5b134c4b2895d0e461c643348d2512ea34ae1ec8d29897a2084693c87510ae17ca692c5ff0d8d348e2348d0983761712681c725169d33de35f8cd109d533d62df83991751339e40d88a91072321265dcb9f0b7d323e2888c8f09a633c2647c965090e159c4b280e3097e206c4548c8e9973183c4ba4c8f907232e444384e1191e25f263ec84310811d4e3a9837f12aa01440268c7d1976157a63ec75306fe255463e8cbb8e5632ea63ec75306fe255438985c718fa2bfc65dc2e912f931f602680510ac6171c482804f117a1cf4006814d0a1e18fc194835f1a420b9c4a447538ea6171c390863b06452b965b086e88ea71bbc027804d06be1bbc1968c7d0baa1cac39685c700a20134390875315ca15823a9c9810a2214e44b486d10dce227c3a98849108e034425883b112f225c453d8ca78c8a17a263ec6ef0b8e0144026855f0e422b96423814d0a1e18f41954847920a22f4006475b8cfa1c823a8c67d0e79171e288806d120a159463e8ca719ce340c4bc85c712fa1d6c4aa88471a422b942e4871512da0b5465d810b107603443a882bb11363422572c75b12aa211c2e3897d19ce31f467a8ca700e201b4027804d0d92137425385ab057614041ae837f19b61c6a423c75b12aa339c67a8051009e01341af884712b22eac1bf85010abe17245728322908f33d44c085c712fa31f468189790aca14445b6889b0ea220ec65d896d09ba1724364475b98fa171c4be8d0312f233d46738ca712ca1594288807100da211c2e4871512da16ac28089811a3a32ec41c883b0eb61d4440d889b1a42252463a86b719ed3486046808b09c233ca68ec2dd12a1345e07184c2908f171c4be86c70a22159463e8ca712ca33d44c08d0312f2241445e85ff05ba254468b832d1a3a1d44423800d12e2034432282bf1a3f074c2f54d1d8b8e25f4681897918fa1594288883b197625b468dc4dd0d91345e2ff8901117202044b8897512ba19141ec86e911321d6c40d8851097a130c2fc85f3091219b45794d09865a340c4bc8cf5130214443748c818c8a25c22e3cc811a0625e467385650a22171c2c68cbd12d9171e67a8ca718fa0144026855f0b8e31ee1748301153225544a480f701ae31ea681cce71a061ca44be8d09193d2db63698b6c9a13339c681872912fa1c546844d158da6304a684c3011a122522686c6d312b1342648288bd05aa03dc0064d0399ea260467385110122023c027804d1a1a255468a897d1a0617fc3138971129a345c684889f0ea6212433e871b0d620dfc321835d192e17ac4a88d1983a60ae268bcc7d19ea2604196833f12a21b2425382ba9a0702440478d029a2b260433e8091011e1acc68588890ea2226c684833312b2344e1bf871a9a1b14446738cf5130202440478d0d12fa19f435986b11a16190c444875111363424371832d06661b444ac89690a02344631a83289a1b19f46864d0f97ba20e2686c091011e1acc31382e51299342e2ff86c09a13024404786e91a0f190c682c67d0d61340e33e86b299eb329c63e807100da150c2a685aa99cf329c63e807100da16c429c85b2994f31f46538ce716b625f2673cce712aa33d463e4cf98cd61c1a65fcb0d1131329e6738ca7197e1594288807100da17242d7850119f13406234866b0e0e33fe3488cfd914e33ee454886c99f326044aa89850d9e01bc036839117ce229c3ad889919ef1b9c1968333199933d6046808b05c60bbc4a8894909aa33ce06b812e99cf31f46738cf199a225f2677cbf10dcd33b65f8870699d719ac3048ce996ce1c1a673cca7197e31f42698ca512921b2c36485c919261ce2672c1050019324e3138c9299c70cfc670c5bf0dce337e5af883a99bb1ce43624ca5811a022c6524cbf98fa01c403685430a9a16ba653cca712f2013402885930b3a157c4b68c7d0aca144465f872316b51d5e3ab884099a7034415f4cd1811a022c174830112aa252407f84d50259329e02680510b2616742af872518dd2d6607f8b5899430e5c2df4c9783b617aa63ec051009a325c63e85930b3a156a63ecca1192e25842b28051009a2614653896d0ab613fc2808c7d12f2334c6684cd983b617b2668c08f01221964358866919a2144466c875b114e1c341b0836912b2336e31d832a99b317fc41c88870d8225f42df81bb1292335e26d86c899ab1d6c44386c099a733442ff86590a2201bc482804f117a1bbc34e872f0c8225f400686c1060208a4443888912920c943ad875101f20d844538813015e1c2c05886b70939334632c8091011e333c33486b512ea1bbc397897d19a2229c3ad8887188e25c2668c7070e1a1b5c1b08ccc999f024404786b30dd61aba63ec985194e25b4288856512c231f44ae4ccd864a2562665c6690e0d3326101869298fb32d441c883b0eb61d44453881318fa331e655870698fb1adc63e4cc58ea2204c63ecc7d0935330e32185e899832c344084cbf92fa) (ReplayFast.packedGroup 6 0x1fdc2f98855111a22b445e8bef130922f63678c52914f1b3c37147f792e21fdc44dc9750c0a25723fbc66915fe26142b886cf12ea024404787f70d5e257432183d90dc6227c44c888d1152207c42a88a7098617e45f58ba901c607ac67489548fef22f44828051001a0f1c25880cb1926252208bc561109614e44b68a8112ea171c037806d117a241408b8d27113619a43358ce5130a1d4c39083891a1a227c44687f710aa352400684b101520b5c67b81eb0bf134b614186989a1b26042e389751136339433589850ea62564656c51116d9226e540897512ba0f644b889810c8a25d42888d270be635444298985113a226c65686e30ea63432693c9750c16257268ec0e3025933de1ec895c998f18042f44cad822e1b2242bc2830d2d045e4c08561109614e44b68a8112ea171c28884e11292257423483d90c16045c35b885719ca17cc42888a91072342242bc60b011e022c3618d2d113e22343fb885507e617e401a81eb1959045e4ba884b12ba182c54083d90ac214e44b6846909c2252425389810b8e013c0268511198e227444d811710ae17cc33589850ea625641ae86d318260aec4a848578c160f6467285f2822f214442b88a910ea20e43f98821022d331e3fa881d1076045e1f984c1022e1712425c981150225d42e38091011a0134028851112c2158c23f8cc70bc2138c4a4895d07b2212c4b84ce986c20b62672c6690cd61c644c2484b8122023c1df86050936204440988171152227443a88510fea212c2f983f1183619a401a8979129a189c3594cc78e561cd4663895c909322341d888490bd1331e4ba898512f22a0428883d90c1635444b84ca38c8a0efc3718bb509352056446881498e722344244a818b8e2594674897d19ee133c63984db129222f4482800d020a2a02639cce912fa347464189650b8e132c45e890519ca31ca3c8c88d0f2131ce4c285c70ac22594674897d1a3a13241e7806f00da25541c8836b18e61cbc4bc86cb0bfe331c6514d219a4e22ba639cce918e5347668e8ce912fa2594026805109a6135c2b14d1d9aca255468e8d3319d225f46b28d211505359e31f850e9a67171c674897d1aca25544c08091011a013402885110ac6178439a872b12f22614367836b1ace1c2469988aa9acf32ac4bc4d6592ca33a44be85c71aca135c2658105108d35964b28ce912fa171c02688bd120a01442b18ce5160933663038cd89aa31b3c3228bb3197e1b8a6a5c88d0fed342e0b085be99d333a464f47c98fba1f22674c9650b8e33a42678cf7920a01c41f14ce992ca03fc63b4cd18e5a2d3a602cb6d1809333631f8328997b0f8c2674cad842e2532651c8bd120a32ac38486d712b200340a6850f191f18fc1954b1f963e0faa60dc645183531ee1df84a2980b1d4c4ac4a99815a0c922b0c5c701220234045804d00a214444b48c0518f6156c2b085e10e66323c6a586ef12f226144be8d5112ca0c044a482e9153204bc651895498f725a42888c7b0a9a25b4666897d195a25e466889650ace32f2667c6d519d132b6666897d18f615344b6897112d225d43018cad199e19a46688965090e159c695895c99e32bbc4104cd1999a33c2656ccf7199a25f463d89690a221bbc392898519a225946568d0a99ef33344be897512e2180c63d854d12da25a467b8c6f130933de36a856b19ee33a26afc34d071133366668c050d9132662ff8627193133de048808f19ed34e63008bb319661c2a666cc7b0a9a25b44b48723130a15ac36a872f12f21bbc60285c70a2234e44b2848712ba11a42de883b108222744218829116213dc5d481311999353e65987069a73353c26486cb0bfe0f3c4b4856b0daa1c2c663c8ad111a21546b24c7b92e230144b485c70122023402680510a2226042af86d10bc231ec4bc86450dc6227c44688551a7225f43958cc71abe26144b284c9079e35965d989749ac71914371889f111a222c30a86c09a7325c4602804d00a2157c2e38091011a178463d89790c2a260428889690da2191469c4d619686227a63dc73518f625f26afc9710e6a25e46aec61712b9331e4c086d112e21cd43958979130a19142bd86e3113222a44538cc69ab7227444d8c129ab30cb45b14d5786c20b4a6aac88d103e12f2666c36106d233326a9c487182d354665686c10c1225d2656c57b090e22244458887113a22344548829115a32b263dccd118f5353e1b0806d009a0da44ac832502a202b42654cad8daa32b427b870b02620d841858ccc9a9b22bc34b887390ea21ca6a5c7310bc1326664c85f49a930ec44ae8d478c1635161ec8d4388d20faa6a0c6211a7f1b0425d849a98f70bd463d8950991f1c9c2f04c59890e159c64e4c058b8e31642da85d5191e2594602897d1a7b136463b4d3b86d21c22647cc590baa25a42e3804d00a214442438c8f12fa13744b0856112ba25c41df849b102222a44288c91130a15ec561897499231c64334897507b232442f94d358cd60f64662cbe30e0d323e4b484870a22323c4b0895d19721b0466288888ee71dcc0354c8f92d2323c2bd898518b21754288854d13021b44048808f1a6a19f435986b10bfe190c69cca9d0d8134de1ec84c09a6b25744bc86210d822224699c89d113634b664086e2999710241fc4c8f92d2121c62c804d00a2323c2b084df18ed323e046808b0a22))) (q (q (ReplayFast.packedGroup 6 0x3243dc941001921e649e800c90eb25140064867923a003242ec9110019210e484800c906b24d4006482d92620032414c90d0019209e48c800c904724a4006480f9206003203ac075001901ce039800c806300c4006402f805e0032015c02b00190086010800c8faf22d4006407780ee0032016c02d0019012e3eb804a800f1f5c003478f8fae1e3a3c2c7d70f0901ae41a806a8e9720d43a5476990ce1da23a6c8670e991d2643387489007219c4014747910a1d1a3d1c8850f451e2e442878a8f0322143c04761910a1d8236dc8970db5203644b885c8fff225c3ff47b1912e1ec23bfc8970efd1ebe44987ae8f4f224c3d3478791261e1a3cfc88d0f3d074644681d08fcb227443d477b913a1dea3f1c89d10511f3e44e87ce8fc322a443c477591521dd23eec8a9104d06663ee8198814f1f7405347d58fba1f523bbc8430eed05ae421816a8fbf210c41647b99086208a1d7c875075d08f643a823c8db7225436d46bd91061af23dbc8810d791e7e43e86bc8f3b21fc35e4491901a12423cdc80f09210ebe3f183ae8ef71f841d747778fca0eba3bac7df075d08f63dc823c8edb1edc11e41d18f3e07420ccc79d033105ae3cd816a814f1dec053406b8eee01aa3b4c77500d5012e3b6804a8ecf1d9c025474d8ed2012a003c74d000d1d2e3a580068e931d2400347478e8e001a608c60518212bce0128af29547009c5514de98c16306a58cc6d71631325e3038c9681e700940794285810e0a12061c0130185031600980c495571b5c55541df802a077a0f0c01503c103c601280f083f3009c0fc43df80520f7a1f0c02907c10f1600b83c48787005c1e1446b811211aa01bc011006d11be044846e88db022423640c1802603026f3c6cf154d3796367870883d309040f44ddf811e377a600c0911801329626d8ca48797007c1e5447b812211ea1f2c03107c90f8e01883e28793007c1e4403b805600ea23ec09108f911de048847688f3024423c40db8036036a06ec01b01b9037e00d80de851f023c14741bd811a06f20e0c08d0381070e04681c2807300ac01c4b0180622c02084c02d0211042e016810a821b00b4086410f805a043a070c01b01c10a460478290837f02340df41ff805e07fa0fec02f03f90f1e00f83c6879b007c1e64de3803a07a20f2c01d03c9079e00e81e69bc30a740ef85ea9bbf08fc1484ddd82fe158c6edc05b06bd3766200850688971ab422586b49baf0f9c3484dd58c362d0a445c88d1116311a6e9c40108b137465cf85c28c6f18dc28647c3911a1f0a6e7c7071b9b121c5f14dcb8af6287a6e4c1a70649371e2438a1c9b8b196c32e805c9b872ac437a4dc1844a0c8a3b7c76f00d536fe2c9871c9b7b14b41a386e686f30de46ddc5770e151dae02588350ed536e62bd8db7890e12f26dac517143d36ce35684250d6536c61d883ea9b5f1b9c5af881c9b5b135c3644dab8d9e1b926d4c75f0e871d0c0034da78a22141a6d2c22706451fa644b87e89b47074c6c645bb8b761a626d0c6d10a2e1b8a6cfc5110b7d367607489909b372c5463a4d9984820c8a6cbc1f50be936562368ab5956a01aa667c56b199d364e2b284c89b2316743904d8f84f636360f582129b171b3c32286e49b1319146c24cfb8d22214667d88509b0f121c50f4d858d261b946c1cb5f10dd3606035876f0eb935fe30c8c6a9afb0a6c1b883129af7150c37b8d798a12141c127817115f601721c6c1a9035a2c121c5c38d00f20e2a6bbc60f07b21b0463c84c29a17227c41e852d1a161b9a6bac5850e1533fe67f8aaa9adf1ae469087089acb155c2aa805c9abf15442a9805c9a4f016402d8356997b06b41c74c6f857a0ae40bd80dc9803109423b4b4b98022d2c016802f00e601d448882d718de357c32c8c5498df1ca45714c6d8c4e1b1a5a5cd6f18de1ca45a58cbd04d61a143948c6f0e32164c6b78d651a4e31b243dc87b0d7935ce1f385bc9aa30efc5064cbd98de35bc03f85a717dd30066b7872918de12dc6a8859d0e3a1c64600868500fe06a465e4b9b805e2e6a6a8cd6f0e52196433e8c550e36354418d8c0b0c8135c634283810e3535be2d28af89adb27d44f989f91ad712045624d69870e1c726a8c7291aa21b1a6b2c6ad0d66198c23b4d518e5231bc38d87190b4a169c2c986271a4e35441c2807f05e224326a8c38904d631b26a4c2950526276a699c4d3095d349e352847708461bca637c72918dd34361c385a70e39339649e807e99ab06a4267476f91261dba64dc5f317ae17a264ac6bd193612f2649c01b003e12ca648c73d0e312196449886498a7314c4ba4c7f80d603c43ba88670f19206e66a881a98a7144454081170ac2150c629897c98d3126c59c85ec98a725c44b0860308fe215642a8d3e90270dfc16d47f78c020efc1f58b350935045e08b85610a222a042a1896108fe1fdc429889d102631fa482c49b10ab0efc4ae484b99ee12f2420ccf70be51fde08b85c715021fdc4ae8723192225c240fc7230e311fde2b081170a8625844b88a810a7a25b44ba8511130a15c464a4117822e25e42b0884b0a7225b454089750b8e14443fb84e1129225741ec898117de26143678571037616fc41e8841111a210c40f88b109862ea45f380e318d11fde08b89790ac2212c29c896d1502171c288898112e2226c4ba895d07b2) (ReplayFast.packedGroup 6 0x39b273fccb51411315e4d689b10902144c2b58e7d1376315c45688b1102a2e1c63e849b0d8216f41f489aa9cfb0bcc66b89869c8f0c2c72389a516b60bfc4ea4e7b891e1d1a723c2f11c8d39e632a804b10c5391e18582f3130e13543648e469cef134c3624e7592e624cc3b84e738c4a2842738c4d51cdf03fc2654e6d88c616f2735c0ff05a939a6247848d026e2a82733cbcf0935399663e85bc9cc719ac5d08cb49cc305fc2ad4e5f9a1e32d272ec47f1a69396e58a87069cb334d45074e57817a144c24e4e5585e62682729c7e51ca322ac3834e4f9bda2752726c2f914a50c2e1858e13936a1fae17889ce861716a418387eb1c2639144a28e1b1c9227644d289cd118e243c4a789d51396187424386c1199e222444387e30fca2f7459682a1054612f425f870b0882064c1b9830b0ee613f41d587469c970dd41b987709c930bc4723cded1375384e4a28e131c8b26bc17889c89c87044c2df4e139c2638b271cc29b1c1d384e70d8e311c72384c71fc9d71c7b0bc44de4e1386c2121c70989d9134a231c4878ba9115a22ac45788b111662f843cf87e318fa1d6425e82a1054638f43a388011c7e13cc2de84391c83101c1fc4e3f90e616ea71ec3d1138916ee28886f70de60cb4321865913a6186414185bb074538ee3a387b3043d38e62438e1b1c2627641b48ba9115a2f843cf84bf0536038c16a89c09c6b038c16a4e2182722af2709c2f11c0f0bcc4c38e0589c21b226fdc46907e535b61b189f099cf022404285c28fd7384c1b08e070fd626a44fe89c319ce0be45014ce793f627d44fc85131ada27e44fd89f70ace27d424081db0a26207441d84bd0d8e17fc4f98d7318d1200e3cc880307f11fae3f58df71c6e38146fd8e2119ce159c51c82f9135d381670286d9136238d45244e37949a28cc2b38a409c0b37ec14a8e37145e28c42408e049c6f387c2b38e029c3f0bc44d947eb8fd61b644d889cb1492387c71ac81f04ee1a1c4b483871c670b944f1496992d2002c4114e219362387e17c8a4699cf26cc52982f913991fae6738a23149a273c5198a41052a11fc3f28e1e878b0f1400387ea9c3f11fc14a8513103a20ec25e85bd08661f843db88110fbe126c27983a507ce10341e287fd0fcd339e7138ce7145e27245188481052a38162898e051c2b1f844084ce79c5a11fc71885131c2a231c4878e1f16661f8c3f2849d093613dc27982a105460f041dc81350e7e38843be84bd19ce030270fc90f118e144c23f881d107612f42de84331c6620445a287dd09ee13cc09c83ab080e387c3db4e3389360efc4e24e158a2611fc14a82f10f6e2d1423f8e149c6326cc711c2f11399381e7038e229c5f0a543f24e23928a388a703ce071c4f26b417889c69c0f386c4a28e27146628f45178a310e1612042898e071155389e70d8e271c5b26c4715c2f11395389e23f8e27139e298414a8e0f0e15389e23f8e2713b22734463890f0e16144c45688ab102a2f843f1849b18c212f425f84f307820ee404a8e209c4f389c3858e2985e226fa713c2951c4b11fc7074e138e3a25147098e2393f627d450389fd13f227dc2898e231adb2ccc6b64df59bea04ea711c9f513f627e42408de10a26255c48b881d107622ac25e84bf0b7a16fc38587070866061c13287690f32385c27b882b102a35b270bc187013a055c09d4e139c36251470b89d9138e27344e788c7121e272c4e485130902384c59987e3093613dc27983c1077204e471084bd0f7222c4385830b0fc9388621c87e51c3f0a846fe4e1d90020fe270dc6d70db2292a70bce171c330bc44d64e17852a251470b8a611466290424387e51c25385e4a28e0309020bc44d989bf0a26384c5998e1589360efc4d54e1391562462708c90d1c1f1f944554e0d8a22382e32186f29c13001c3f84e079666381624d83bf1415380e17889b09c0314946ffc3c1093537f61fc8747100137ee4e68df99396159c4e44df79442287c2b38a1c9beb1e5454f4df38fca22226f8c7ff07f137be24384be9bdb0bfc17a89a49bd737ac17682f9138137ae4d282e3134d378636b86d513f1377e36b8910928b25145d98a3f0af628c25d9c56b0ae228ba4a2ca57147a159c52549418446190249eca530a2e291a49cc46708c21dc249ac0e9098524c652b8517149524a6018802d099924960d5810c9243112423d491d933a34b44c34911922224661b4870a922b069c0a7491197ce276a486c3710e151a2e03c868a9213115c345890380f216c22d6c01d00360af22d4c5ad00f616a247cc07700e616c2478c6d30d9e281a01dc08b0075238647089a705ce261a470c2fd05ca262a46cca4d0a2e2902468c8c10abe12b2460c4b102fa12b245ac10505a922a636886d313f122764118517159d225e0688895857a0aec12581e491270ffc27f83c7095922360ec85ea910b0a4c6f048838c022eca006c8f10019220646e888090ff236443f487d919a21f243dc8f910f521e647a887890eb23f443a486791aa219a42ec8c910b9210e4608842906b23b441a482d91d220b2414c8c51051209e468882690472384411480f9176203a015c0190055008645b80208faf003c3eb41e9803a07a203fc2671bbd00ee00c803a8073006401c40378106008c01b400b801601fa006c93900192206492800c90ff2484006487d922a)) (q (ReplayFast.packedGroup 6 0x1c2c17989871d963bfa788c9b1118a253419b86d7052a22b445587c316be1f3c1798d150dca0c4c18889870a22190c098821b09c212bc25686cb0162035435482b503a6094402e8f0f88361432786c6d71e1a1c2433589b69e1b0cdc4558b5f0dca19144da4f0b93d6267475a8a369a4319d41eb8d2117853c2624484bc9e0f39c44b14f05996a2832781c5171a2a337c2de4f018a2e345249cc0891271194e43086529dd32f743f94ba59c920bc45d289ad1dd215942b889af05e6261c75a8eff85ba269a774c3690dae0a5438588ad1dd226c4240879e9dd31b5c1b4870b05e6261c4568ee9135e136c16e89a71d6a03fc2cf803b025604b40ba81be9dd30a5474a4ba59c920bc44de8307174a15942b58571136226bc2a184d3160a142425781a3015a246406a814e974b0bc40628e49137a0da439789b90dae1c2c45688b117c231f4179898709c23bfc4d882dd134e00ec4d58469174a26bc7388e6b01fe13341c68ee89dff0bcc4c384e10a8612bc06588289dfb07ac5d64efb81c63a5a77cc47f09793bde08082d49deb03fc26d812c9de71bac2834ba5890e12fc2e180e317493bc63ee88389daf3b5c2834eef85e226ea776cecf06253b9e28c8ee69dd3114c2d7416388d232d40b185c29dcf04d427b4ee5806a0fc276fc1a7015d3b5e0d3850c9bf7170c20785be923305bc05580da8f2300a40118dfb123517967448a9e861b0cbc1894303806e0fca13fc6d7123103162f2827f060e23c44ec8edf138e27344d283031dca22b445588b30f22352c5f08cb116be3b5c295852d061a03120ccce051311047e19c86e5045e0c42062c9c7129e243c4638e0513121b1c36485ff09a627244e280351dce3ba43b287670f023bac7768a9f01ce06cc0cc811f1d7e0312776c5ff13a20f6433b85f29dd70dd41b98a9e9dd30ce43728651139d3b9e22e83d507e53b962f2827f060e23c44ec83031dbe271c4e6830d123137ae328888c861b15c45ad89c88607179418188ad170e275418689a4860717944ea827f060e23c44ec83031bd53b8e385837306ea1b9c37185bd0b760ce4208877086070c0c4d24deb9312275476f89c7139a24642b28571139239c46f54edf934a0bf46f689cd134a3b7c770c2e513813b7e4c489d50a4e0da476f8ed711553b7e5d4870b1392159475a4edd883211da76dc9510016217276cc8891daf2d7c5b64ed59d420efc32781d51872126a2f2ce290bca0c1c13f88f105e23b526dac5271b693b564d989b106d23b4a6aac8ad07b23552769c5170ad63454768cbf10e153ae6512866b144d23fe1fc8805009623fc0034407880e16f22f2ceb90bca26fc51682f905ee29cc70289a29d9f063404e813c9c0f181c2f6425d84ba087a2f2c5e51c3d14ce299874d1061179675c829504fe0cdc18388f106d20bc44d6894b11863b3c38588ad11561f0c5c38b5f0f9e34546de86e506260c44295822f0ece1e043d185e51c0e26ea2f2c2fb0d8208bc76880c3056a071c2f24ed18002025c15a85e58bca0782767c571135e3b3c5ad89ba9d9f37ac17d8ecb130d3b164f68ec5133d39b62958e6c845b071c116821e9d9b130c25e80a101e13b2e2b285711ce226ba764ca9b0dc9025604a848b097d3b1e22e85c29d8b15942b88e7114713b0e26984e113253b064ef89911d6a287275fc48b013a12fa75ec79902793ae675c8e289d7706242df4eb984fe0c1c47883691c3e149c68a8899165a1c2c2ba85770e120cdc14a87cd0622097c189889f0f862054277883715be0bc44a5890b0ed22a7c3cc813d017e0ad424e81c71c993ade05f82b49d6b136c7374adf890a2b7a759caef0f392dfe2c18b7e9d3f110425e4c938b062f8c5e145bb8aea3a7a13fc30704fe324c4ec895113ae16ec62b89c68b77275c36b89cd134a37b44ea8369139e0bf44c48cd7139211fc5d489c5115a22bc45983bf102a21cc3ac85bb09353ac64e98eaf8cd62742756c3bf07e13aae7268d3e9cfb15c474b4c939926387a726c483090a1d0a649cc931c9a39f47144ea988fe28f2753c13d062539f673e8e489d4b0efc24f4ea382621422750c61f16153a7e56b85bc9cfb0bc473e4e9d816e127a652c955129232944b24e99877e17ba73ece990ae239f44d74e9b85e6261a74cc29506d21c2c45682f3130e1b2426d8e95135d3a5e23f84be9d2714a47494e9588fe1e7a749c1b90b7d393636b8e289c8f002c0174e3d806a0fd26bdc64708ce1a42649c27f1c7a324c70c4d798dee35e43794c93860e315c2a186f70de6093c183804d06ad315e2a186f70de6093c6498d7b18ae05ec02e8afb0a1a02ac48a4c578a861896259830b88520f1a13fce1b1c8e0c2c4ec827f13490c363608625138909fe4e389cd1396273c2b5894f121e231c62b891905460a842898481115a22ac45788b1102a1f8c63e849b09ee13cc2de83b907820efc1868135061210c439f88070ec611b40ec864904fe08f262bc56b12321204707430b98ae26cc1858e4c9d1f146c6ff430b98ae26cc747830a9d231f544594e8f85ee1b2426d89969d17293c3358a5098af0c2c62b89bf1d160be45394e8b9d1626fa746c2f713453a2e17b8cd71345315e723830b1c360bc462b4e898a5214943b24499893217b2743c2f71329215e23488569d0b144465a4e838906121439f4e818a4a) (ReplayFast.packedGroup 6 0x12143f25011886611ba807c5c5086a11b2806c53d1725402e0748e96a0130d3415f48cd8772126a464c8cd0b5a2322803c51d200b1b4437350038902147424e500188d21a5a7ffc5271a293ff626a84b09ff7149c7dd4f1d9e3a00da7fcc43f0be53fde13b83909feb089c1c0832a9fe71b3c28e857b1da23eea7f8c72d0e313fbe2c183d5097931e663c8c169fdb19a42b287189fd706740874fe987721d1a7f3c70b1706161a7f2c22706553f8e2b78ec69c17382c2f44fe18c8a1ba27efce4d153d3f7604b813a9fb731e42604fd98a8612ca7ebc56b0daa1c2c27b836102620c927eac52f0dc53f4e12d876e9d7715cc75d4fd181de12fa7e7c5a30a0d3f3636b83751b752eee3388bba9f9719c42c1870c9f931c9c38c440f881a103c6324fc782d205946304fc583ae3932662c58319893f0e2c6871c9f830ccc3724fbf8ace32d27dec26304721dc269dc6d71a753eee3678c129f730bd442e4fb78b2e2be27dac0e30362049a7d9c4d716813ec61df8469155633fc456864918e632c43cf85ed1b2e3ebe74187a103bd3eb6097812b01fa06fa7d5c0550032007410a821904d20a427d4c2f110513616367866b1b093e9e19f86e89f4b0bcc4214fa38bbe1b0c2ed4fa1825e04ac0ce81be993b11fc64e4f9f877e076c6344f9d914631f46844f9b867e171466f86e89f33228c63e8c849f2f32d441e883b17c22d7c25e86b70dc53e56322800c9f270f041dc8abc9f231f8444c48cd85ba23327c7c44f0a193e360d283889f171a2438d4f89834206fa7c3c5711bbd3e1632883410dd13e0e26884ae9f03035c15d4f7f898233c667885f897332e641f94f7d87b60f745504f7b86a60d5402e4f79869e0d446b2805d08521bca7bbcc570a861bdc379834f06a210a402e4e578902395a7bac1450a193dce243879e9ee30c94121832a9edf3d6c2f44f6d971a21ba727c6e50dc60d0c1a0840f1c9d3d0e2a686f30dee093c7a1805d084a3dae2ec85e3034206f27a1c17702f63d0a7b4c2d705a602a41be810a9ecb24b436c89fa9e770efc2408dd79e7617a26abc6d3199324b44fd4abb92da002c56747e9852e1e7a1cac1d715750d160f58d5685930d1432886e484af0a5c3f242338d9e1914300866b19921c2411985f310a632c45af88710dca0e5434942338cd61b3c664870904ae0d8438386010c8a00a4119843f1bae21c44378c7319622d7c2f585e9176e2eb437186e5074a07ac2098169046e3d943f487ed07be12e416447e9882607ac0e283610fd21d0c1e1848505931e7c16482d312a53d960148f649baf1b3c3358cc90e0e10fc11980290e12095c0cb86010c8a3ce4348876f0e9e201c3f88dd70bd22b2445086e3081e16dc2354dd7887e0e9420683df0ae211aa664c66b0c021b3c32288ad115622bc6398cb116be21cc2f585e9176e2eb466486e30dca3ce411b81c5082605a43b587a51bce077a119c66b0c021b3c32282330e0e22b44578c7310e6375c2f4423387b20f3c33586010aca08cc79c896310e231cc5c38de912be1b044bd8f6789a61322119c66b0c021b3c3228f670d2608cc5db884515922cb44508709072a1b927b3c0290cd61804367864510e221bc4368c7316be2cb42f585e9176e1b8c3728709046e0ef40b482571ecb1d947b0485189a212b2119c0290cd6180436786450d221a4c23283e70bd221145648b2d11421c2437186e504ae3d840b482330ec9095e33586010c8a098412b8bad10a21a4a7b1c1a302113d8621f8197153d3d7e2bf8bc2803f006c00f84b49ebb1334229c45307c53d6e1d884ac9eb3022404183f512b53d5e2bd8a329eab120427b4f538152036a786c7330ded1be6399853d0cb21be2724ce4905e226e41b48f0c9ea30bcc0614cc58ce20f546624f4f8c421b027a6c15d0a653d2e32286909e931dac3294f4791321f742794e9b8faa2292724c0c51c920bc474d89bc9e8b385424f4e9b9682138c74d4f438e62153425a85e30bba112421084789e83142c2ef844508f13a9629c84ae8ef302f475245878ef2161a79fc3d914113cf62ca85911c8d3cee564879c9e73022404386969e6f02340488a810bbd3cd636b83730ce61c22799cf33011a02442e385e29e67023404885e09d6f00a401284c09c9f11ac5d2c04b10150cd614a83351d6d03165d289d9134a27340628e4f1e6615942b889c905fa262475a8ee09e670da436b89cd134a1c2c4558b5f16da149c4e382fd1312144427084af01962172798c52d06761b9a797c83d1a1639b43b14f2d867219343724cc9975a191466485ea9d5f21ac33c40c5974a276436b89cd134a03144eb8e4f0e5e274c1b48283138a188c2348eaf1a9a1c22757c72f13a63abc4ec4f2b8c921a4a794c1ed0be9393e5d28e4e9e4f12b4792c41b078d3c8e2848f21923212ca5d2cba51c513c7e1ec83ea9e3b1d843b34f1b9dd20faa78cc5bd0316171278bc467082a1a4278ac48109353c4e1e88f089e2306e40b385be9dff02c42594ed389aa12ba70fc543095d2e965d28e1e9d97105c3484ba58dae0a545d286dd066e0bc44a5890b1d9626b42938d15113e226440a87cd165a0da4769831306221c2c5c187090322097c2b28a9f0f2a26c409889ad0a12143c20e856302aa2b7c09e4ecb85e22e9436e8e490dae031418383691da63c344dc83591e22)))) (q (q (q (ReplayFast.packedGroup 6 0x21345968b0d168a22f464c8f290be6128c65283d31865424e5ee8c16a123149c8474d078122023c683508f877e30442f486b7211b2b2445086e2a117137479b896112ba11fc1ec83bf097a17a4844cb8d10393cde4b285931e6d421e2438e0f0035212e4258974a10b2f745968fef0ce2420635b87069eb72f9c4aa4f33863e1bea68ec12f025a02a40874a77812202342b285710bb625b2482c2f91299212e4b8884b120a1444629896d1d762602425c971120a25b42b88971120a0234045884b12923474623888717ba33dc2614905920a3cca425c971188e221c5ee86ff096e01b4038896d0b62212c2578f5b0222311c4488c7d110e2cb44448b8d170e180c480808100de01b445c80710bd217b43218239210225a453b89810d9e22f41198d0b0c9e23d45d4867700961d944058a9f032606246bb846d0b8529de02780510df6142453b834d12314206623888717ba2cb444486031202020445c86d5090e006c46e8ccf0fca12f413280e701ca07247be484b92c211fc4254ebb8ae21b3c48080811172311c444888711222e1c5af8b2d18fa342c45388bd11ea2ea4328864f0cee3aec3b84bf981ae12ba482c6030d8202440468887165a42044c086cf120a176c5fc9084920b222459985110ac214e44b0847f120942164aa8887165a180c84089810d9e223c5778091011a176c2b2870b06c22574841c3d91aee17e407182d183d60b42840c88f15de1ccc4bc907f99ee220a83ec33313b541ee1a68322a0330b5c80c82d4a0eb0af415c817b20e941e615c907786920d2c02e5075849e0172839c6e30dce192c19d8762a0e31f7c458506f8b3e0524284506d89a612b2835c42b02fe017273dc48d1cf541a63f186d509e63d54385843d031e025c0ac82650ed21dcc3cc874702760a843f24d958daa15ac3608889110e22446678d3f0fc62cb463e83c1077e3d5438585bb0b7a063c1328d94a0cf418c2a98d5f171641961a786f49beb13f4279818f02ba37d2831c6f70de60d445c5506195620d5437b4c458c9e311222ece6d0b7a16fc22e81610ee1417e4aa800b10f9417600b80150bdd416e45f89470ed54166809829d0e8d3e3e7c78508a0af02fc7498bcf18c141564a4800b1085414e2338525205d414629485be9dc33b844d24c4f83d625c44ba895d0c4e25e42ff8c4f022e1b0c313804f00a2199c37b820b12e225742ff806f0e3641440ff804f009a0dfc1ab50518c8601bc036804f00e201441a682bd016229dc319850d108e25a4068896109021d061df8740989f190c33485f510a632c45c688710bd20efc4b08053189d413e047808b04253dde14087709e130e94784400980123dda7bcc0091ef13dee0048f7a9e7b002479e4dc38012370a7a1c0091e8535e60048d789c8f00247234075801201d247cc00911f101ce0048072805b00240164077801201da017c009005d24a60048928806300240184d65801235926afc0091abd37160048dc498df00246374c0f8012303a5c5c00917152b560048ad480bb002402e4ab180122ac2569c00915a5319e048808d18cd0c9e0bf8173064d41361e384b2a0971b542bd8706a093106c2015047848e0a42822c6450bd5410e4568b87151541061208228a07f0efc69f503d82e6054281dc2fd108540ce004884715620d54819887906020aec0698842a0730ba443e50338012211c558835520661c8c81bc6f7206b05f415d5033801200b401782d710fa211c55883550cb20034330864300e601d4015887507220a4415d82b902fa05bc0f286f716f2085c39888270bfe2b3c36b883510ce19ac2348cfea06316141b7870ca05f15c42de502d8e4e1bca1cac3c107720e523bbcb1707b60fec3bb488d8bd622340ea8abca05712ec24f5029820e0b52813c6270d9940963138b0ea0471c9438d50178346042a80ac3d91f53121c2b384bc9c170f8c2674d138c0e0f641df8ee4974f160438548fd8a7a1bca47ac583178523b6119800c91d32f8473e48e58a3a34fa46ec4870af612fa46acad708dd23263ae8036918b144470548bb81c62e9a2d6c72900ab19f4689405389ba007e39586c8803b0dbc3b8401b8daa15ec38540198e4a1c72007c4870ace12fa004c009001e21fc00c901510f1006600485ad10ba3e94029801b00323814270812f0256007c0ce85d7037d003e007889f170e23b447a8055003a002441a88bb11a9015600485ad1f4a2172007c0090b5a21747d2800f103a405c47a8055003b00242d6885d1192014c00d801905e223147d4801c80ab002446482d501c603fc46e88e51069007602a8019003a084c10a8627203d22ee474860511920b5416980e301fe07ac46e847f116f0f647bf400fa02e23d445b88fd001216b442e82f1118a003c45d4fab8a4e31927d4c2cf024e04ac0cf84e3037d22de00485ad10ba3ea480b88f5001e22dc7d548e588fe002426083d910cd22ee36387291f5522de00485ad0d8e217439a872f11ca3fec43d400f91d2002441a8b33171a22ec45b800f0bfe189c00688d51bd20efc585887b0bd208e432186470b5a21740eb82b10946127c2888e830de61d8c398852911c923b64748c4711d9408623f84c083171a1c2d08720831306240c5870aa03f09ac148501d8e421a7438e501b81fe13645c8501984e607f280bc009202b16b47dc5013853e) (ReplayFast.packedGroup 6 0x5a411b84130646392c4ac4117809a25f44ae8cb9009a25f4028898510962594367856500e2045c4438b2d07c6211c26681051eb5045e02686c112f9014636e811712ea01445e4895c80a3013c0288666979330642b2804d12fa01bc03680710c1e2f242c68f3712d2121c610cc790d8130663968975179301344be860f12da1b044448b5f022e190c0288971078e42445e48961108e30a454cc4ad0966032c2754117929a30644bc811712ba30cc61e871512ea01344be85ff0aca01bc03680710d820c04444888712922d7c5ee8b6d12b22a6437386b70da2305c610896895330234045832d064a211c0558a99024d30f6048808f1a0930ce4ae894d183225e408b85ff0aca01344be806f00da01c46148c3d12ca258425684b30d82221c5ee8c33009a25f44b286c1111e2bbc275812312ea0f642fc81eb05ae327a624cba508d930c6404846c983330c4256896112ba306461ec06f00da01c4293851d12da16344b44c318aca01344be806f00da01c44ae8621183230a44b286c1110e2f746188c338b1a25a42438d309863013427284eb0966032c4234c2980de01b4038859d0b2625a428b896c983301344be86211ac232045e4c84700de01b403886e30dd21b44369832d12d225640a68a77999a14324aac645211a17a24a6c051078d18be5f985e8822f024404786af0e221ad2026c97114ee045c037806d00e201440268979113625d431784d309ba41344b2895d12da0f6442380d101523b6c60c8bc90c4e253480c82df12a93066038806f00da18bc028811714ee413442380d11db602ac4ba895d09a625941ec84dd12da0f1c44d863318921434422896917ba3ea25e4c091011e1abc35a86690cfa1cbc2f9898513021a6e57788af117918be4b0895d009a25e43178627129a29dc36183bf12ea226c048808f0d361ac432186590bd2260442690910ff625b426b84e312ca344c4a4469b809a25e43178627129a29dc36183bf12ea226c08b8901010222e4334867d0d3618e44c286f313021b3c5e4896d2122306429386510c9e1c1c5618c33115a259440a84db09463b5405d89489793045c048808d09ae177c4b28ba38aca210623f8d2a8c5f25d444d804d12f20244047884112ca11fc1ec8ba30cd219f43178d29130a1ad42b8873512d92e8e048808f0d5e1acc32186590e6a304461e8980908325d444d804d12f229dc048808f09ae136c4b6894910821abc321865921222602420c04d12f2045c048808f0cd219f43178639130a1ad460c872f1302149c36781bb174501366ae811700a201344a883c71082258425980d1108d210642089810c8a25d4119898512ba045c037806d00e24264848908f12da14746338968908325d45e4804d12a229dc08b808d011601b4038805110821bcc32186330c5e40cc6148985103e159484585ab0a1a02b40558127209a139a614c04d12a2045c42086f7069a25645e4896512ea32ac69d88ad196241fa420cbc912ca25d408b909b0e4625b44c28cab0ae2425c4568cb110812f264ba8a7712ba135c4b6846909a6258426d8949009a25446148845109a2cb463e8c3121323294334866b130a1c640dd8bc89863045c321864513021bcc37d8723069a26144ac8cab1a7530a653b84d312c225746188117011e022c2f485ed1bd2190c0e989810de61b0c10c8c511299013653b8117011e022c02782a5185201344ba8de309a630c44ae89610bd217b46f4864303b626044a686f30d860862026c96512ea30a41528a771202020402788b900a2378c423809312ba0f1c1ec8c49009a26043228c451bd241142f48c9712c207740eb83b5129a13743a3904f12da1d9c0f5852d068e17e465f86e8809b045c027804d0de61bec84d872312da26141ab8cab110615c46598cf6989325d41ec8847009e0a946f18a77022e01bc03680710c8618cc2f48c97077e25344b0904f09c212cc0f581ff123202a42fc8c4905aa14345778c4f06c225a4457801b130930a64ae8051022e29dc614904d12c221343fd83bf213e252426d84e312ca25b42348d2f07d5427e028811714ee30a48268961077e21343fd8b45108a2c34152806f00da01c405e849f08fe12044b2896909ae25b423483eb1c7a0f3c4a6897500de013c4238de3209e07ac0ff8bad020a2c944c24c29909a1fec5a28845161a0a9453b804f12ea378c4ae8c2909a6138426e8965129225b41ec84690bf20fcc0f58035209e2532614c04d054a2574058896101c20efc26d8c29093d29de08b8a7712c212bc541c06f00da01c442380cb01a225241798eda94ef1b2408b807112e22a0c4bc872f0e521cd44c0898512da2574367852714ee25d45618965108e0f8c266810501f225544a48be7213b06ec65d4a8392e21b24541895d12ea426684c896d21371cc439589810466261284cc617212232944c0866b0e46261284bccab0e0e1b5c67b895894ef0244046806f00da01c42b28a770bb625944b684cb0ad642564b48509015a211a541c9710d92045c037806d00e219144c087310e4625b44c28975108e32ac541888315de22bc69d895919ee15942b58adb12d133de423806f00da01c4383870d0daa0d844b4814d191e1432541c3cf19ee2594266810501f22a0a7b6c14d0a19329623483bf0d223db42f44c9999661c22619c52712ba189c4a685ff108a)) (q (ReplayFast.packedGroup 6 0x44862bb8a9ea23f1474453511d8c360efc1f5511b828a0ca288cc60313a1445e0d28508a22b0e1c1c28edaa22707c40fa81dea22311941de83ea9fbb13ec27981911fb9443e06780aea21b165c885c6830e31442610d8250a20f040c0395105913e20546325103835202ba880c64308b61aaa87fc5270ae22b0c23f86cf115a22ac458881517c22d7c63e8c6518c212f445386e7205e0f040b283dd0ca23122222c4451db943f61b8829b059943ee23f8ca2a1f303d403950f7818a270a64fc6cf193e229a87ac23313a543ce0d682d4a1e3028c09d50ef877e2552876cd3b17e2022a875c4d7099143a60e7821ea1cf161438581930989439604590e397e209fa870cb2d0fba1c2c38384f304ca10f443450df877e43761ec86051935436e23f8c10a1b3270c14d89c0a1af159c2de50d58a4e1914869c47f21a33e4437150cf93520b7c4ed50cd93fa076c4d450cb85ba0bc44d350c983520e22863c50f0a0e05cc0a750c580ae158a861ca010c8a27f2860c6e30da63e9c4e150bf815a053a580c04d0e3a2c0438c50bd938242ee1738988a173185c6a1c3bf1a8542de3028601142942d64e989c713a237a44e250b3809a002c01650b1a09e27426dacdb51442147451f4abf8906075c55f50af83762ec460f50ad83f60b4a855c17b06bd3e2e1c28f8aa15316945b850a788fe18041ec83bf08d23c6c60b50a5809a002c43d50a39426314453150a184d6085a580c1a91601427e3958718a137074c5c0427584ea391a84cc1070995425e179898aa12b0bcc4c94e47809a391a848c04d0b4e002c847d05f211b00bc01682daa11736d4371507f85e226da827c2f313354116302908ea02f18148484e498dfe39222aec04d02de01722acc55900b21572652c6171949314630b8c50872b00541ca4f7d80523df2724c2a51c91047e369811e9ceb23ac73a4ddf860e377a798c6d31e613cb63698f2c9dcf1b647734c978da6325a6f5c6071bd53d7e36a8f5e9ec300a47b0490d8dae24326bec6d71af93f0613782289eef11341f14f63815a3d8a7adc04d001620d279bcca313b93b5605690169d8f032c0574b9b809a2e6a75dca2b14ea39f451d4e9f85a638d61b087089b5302c415d4d5d87b20fac55987f2985f06d46174d5b831211726acc56b0a2e16f269ecb3318c934c61bf82d29a5f130c683cb151751341607f82d68bcb19bc2f24cf790aa4062666c6cf17d532e66ad881c995715d45e14ca981ae13aa64fcca91131325e19b86e4990313843654c7981620b0263bcb8d0bd1319e01b80b71b51314e31586c698a30efc627c52712a9310639186c6987b07142f54ae195c207e2619c0b1065a0aea614c6771bca09842fa4c199ab21b02602c64f0ee12f6e659870c979333bc3844b7f8a4e229a541c3c11a7d2a0620b84110b8926162ba8ec69303149c609497d865a34624bcc6490ec525d632c86fa92e3378c10c496d8ad62f6a4b2ce890ebd258616e8eda92bb098c54f4959890e15ec60b49518e16064c25f494d88fe34fa4a4c343120b14c437343bb8a5e0eec24d490184fa3dda45cc64d05021a4a423c2d7072115861bf82d48743039c2c284be8123110c74f408f97ba2cb45bf408d976a400a045c6d31f81020621a84430d2101c617b8eda80df0bd476d406d9c6a3a5a026c04d12e901461d08c4a809f186c1df8752809b01344be8c77009a25f42b08961009e26046298081130a22e432187db12f2211c047896d011a022c037806d00e201444ae859d01222e5245cc971009a25f4301856112c21b044448b8d183a2572040c04f1302314c4b8804d12fa180c2b089610d82221c596808d212e023c4b6889118fa3a4c4ae808f12da25c4026897d0c0615844b086c1112231f44448b8d011a013c04088b916163074740889b847239e2047c971009a25f4301856112c21b044438b2d11122e34046804f1302314c4ae8c1d0c861bcc8168733011d215615e80a918dd06ce0d985be8123144c4b4408d8aca022c026897d00e20f8c2648d3d01161584026807109da0144423408b80e225c4026897d0c0615844b089650d82221c5ee847f009e2604629806f00da022c07184bf0aca42542b0896108fe12fc2b2804f1302314c048808d0ace23744b689850e4e177a045c04d12fa0234045884706020bd44a489510192049a3a9c6c115ea17b22b0c94d0ac1171e32c8c408ac3013c4c08c53150612ca047c979212e2612027c04f1502023c4b0847f12ea01344be851112e2180c42a408f809e158429c896d12ea25c4026897d009e15842e38a810a221b7475d8c47130a22245af808f0dc61ba4369832d12b21d4c38c88470c76045e0a68328811f013c28886dd0c8a25e46028d06809f045c027405181f2382a027c971009a25f44ba8c4711122ccc5c68847009e014415e81d30bda0ec4259896116162572028c05100de01b403880b1015603442848961200625a2027c971009a25f44ba8c47111e2bbc028806f00da013c0388edb1bc624144ba8847011e022c0378071042607ac0ff895d07c617e41ec8965109704142674117913625c2028c04d12fa01444c286cf022e25c42b286dd0122023c4ba82330c06311c4bc8889110e2e345af8b2d0e0e1c2c5e1866910961ac42e6873690970d843678901010222e43218635114e1b942f485eb065a) (ReplayFast.packedGroup 6 0x494e1ec8c9aa4a3166c927c00b125100c626584c9020a00c22e5c5cb0b9a1ac2926c9b505fa2662925c0ad0215492692486b10d861cda924c42108ed491e005800ca48b0bd4921c2dd13d9490617489dea47f05c485f523d8156488a91dc8a1011548e654d808aa46f08cc535523580b2016c1ae523393d60b844ce5231835a445a917c8f10dae2812916c70b0e12482c335920ea4571f3c5e65229835a06942855227818a2812912c0c5140e27f44ff82331401488e0b7814ea44328f45348baf1435487e14a8bcca05740ac36040df825604b40ba80dea43b274c90dc2f313394866513847f146d485e4fb847f13e947ee8fd8a22a40b29cc53a8a2d240a295a90aca4f144a33d451a5213937a27bc16f89d6a42329d451d857114a947f68fe8a32a41f293c2b88a34a41b26fc4ec82df13e1482e5378a370ae22942904ca6307b22852903ca3d14ae3eac51652058a4e34fa901ca390ae2294a900cb670e1547fe39d86f2a3fb15c452651fb8a4e29328fcc35100b947de0a2817b065123b6476882ca23741dc88d51f58352068c19551f384e60e42087c1a3015a043a8f8ca670a3a290a8f7c3d908fe0fac3fd87b6a3db191462f51eb96162afe56f84a3157e126a8f4c3530cca1bd28f3c67f0d0242ca8f2cc650936120451751e3829614228f0c2a30fc1477e058812e8207040c26751dd89aa2fe28edc4d523a6035c25784271aca3dec8ecc1e30581475e0dc81bb1e3947563ee88869c4304d471051d381ae3ff28e8c17102a547362d391cca39f1c948c251cd8b4a391a32bc04b10c6195a8e5c3870b321c8277fc5111dfd472619b8c97238f3a6c18951c58f2604ea811c6852045036e25888c101b5470e0fd82d8a38317342e484aca37f144c85751bd84d61ac2786cbb10939198e37986631e1946ee0d6845704ee46e60058874a36f1e8c3b351b5865a2c8a8d9c00b110146c628b8ce09d472db418985111d4540461f8901107e946be10b8215048a0a428d6c6870e4146ae63780dd00ae07928d4cb5f1b41469e26f9143095d46961c282d2a34700ec272812aa3430dfc390519f8d020a2c3574ba1974217028cec47f1929466e11486409fb711fc7ed86c0a32b35c438d868321651bc63789194a333034c15d5197869a2f1c8cac2bb01a62e2a67ac6cf0a4e33d4373857107260e7c65d8ba899eb149c36785711132228c5968c7d19e9464e1cc85bea323147427d518f8d521a8c128518d8a12141c0a2918b87fe01728c4c34f1b81461e18082e913154616607866323071bd437985551ef5399e28983bf1cce435a55ec319062a0a84151833b06722af28c0c2fd135d45fe37b86f30cc7198c7bd517d996a282a8bdc54d205945e635385dc82a30ca40d28150a2ef1bec8bac351069e01728b9c36b13c145c63929171181e0d3c6b251718e4a418a833c73320cd45be17489e0a2db0bd44e4516b85fe26ba8b4c57b1a5521a63848b8310d1459e3e78d7ca2cb2ac437d506b8642449a739c67f0d02002a591c4ef11522c8a30ec61d1ce626d230ec6030c3a26da026c04d20d541d60269074a0f3013483c5061809a4182833c04d20cd418e0269062801301340044f79809a3de27bdc04d1ef53cf60268f3c9b8701346e14f43809a3d0a6bcc04d1af1315e0268c56801701340054d65809a35926afc04d1abd37160268dc4981f01346074b8b809a2e2a56ac04d15a900e6026803880bb013402e4ab1809a2ac2569c04d15a540f61948323034a40f28b1c483090a2a8a8b0c6030bd1457e32c8640a2bb01342a2854100b9456e0bb8f809bc7092c6f14ce5809a16842d18ce4a2b3013443c85a70b4a002a8abc71b04ea0b6a8aac429085612ca8a9c36b14dd41de0269076a2a3092c8a7c17f06b945361278f11849a0b02624c5bd1e2231228a5cd830d21114622891498a1e2c94283914782e642fa8a2c4cb021302a40844dc9835a372278dcf1b0981450e026854b0a9e017282cc6b920b14506386913f996617d25edc66b17b62eb289ec5410a1944ee1b5870ca27344dc53a86d1149544de36786d5149144d653686cf14dd44ce52e8c71860226622abc04d2102155c558817d0de20aea2abc04d0aae420489185110d6e1bd41a9834d1aca37844fa8a0722661c7438d88270aca115c344800b016a06ac2d380b101920b544fb849d131a31c44ed5133809a155c37a834d2102448c6f08a0706a63dec20e901f04ee1a1c89783870352069489989da9e570a047955133904e02bc064913185ce2632897c04d0016209a896c2e913c5407e89386408aaf01348409123060e386c36c855706a61bc47bd841d1abe28fc6b28a1f0a2244a4892901f0e3a1c6c2b2845714861a244b485a7145e44ae64e8a0ca03f407c02683071046449c32082770d0e002c1c381a9034a278c0ff80af05ca0adc06489b10072084a894c67d0c821c6c893c2710451155e02686d92102448c6e18557143e0c1c37a8659224a05f452086430a221adc8938a4705821b1c0e985ff1aa231a2893c6151606317a892ca010db22912891c04d0a8e15247bd8dc2a103013483086f2a06f01341a690371b853b7e57788af10b21ee433585712102305a099c1f10c2617e205ac1ab1dbd029e3b28743016a04cc0534d958c06333c28984810cd6365285fc1a3217d048609081750379))) (q (q (ReplayFast.packedGroup 6 0xf249c68f25078e016c21393a309a6141c76b890925de16c29d1cfcf095d4e8603a807700e623b29cfc23313f94aee17783c909ba3a9495d9300a73b26fc9cdc2f113b14e664568910989f298453a8a6f145a295c4788c4ea72f482451b539585ba276a92ac47900f6112492a5393937e4e4617289f0a71b3c3c177938d07914e3e86789c2a71b3c941e392c300b2109c89e85a30b423f3c95e84af0d121b0c38d538b953617a29c4d2fd20314e1e4dc82e513d54e164da82e513cd48ce91989d2a70726a49c0c2f113854dfe4dc82f113a54df64db82f113a14dee4d782e513c14de623f8c68a6ef3f3c15d4b3593e628144fd89ff13ea280459a89f6a6eb4bdc5125309a61228ea9b9c9b305ca27929b8ca6d0a4e294297bd2f714cd3f0e3958fc2a6df26b417289de9aab294c50b8a7314724cf46aa8ba8a1c7438c5b6536d91e21b9a9b5ca0326d32db49b3cbf11a754d963358d3aa6c723c43738333140e3eec4e15361a6be1b4c996535f8dce0ccc60989c2a55f4abc6c8845507c54d765338a3b14da29546a28a18a6b70ccc19f89c2a6b314449abd10516d94d5607d90b2a6a72db4500482f905e14d29a8c5890a0d4d3e179898ca69b0da44f9534b89be2fe29a4c45309954d1e1968c78a68b02b401653438ff621da6b6cd6d140d4d0650289fb0a4e27d299fc36913fd4cee0d5933aa67b480c539533b8346142a754cea914594ce6539933785fe26fa45ecd3b140a22f44fd53358b1e4cce96f8508a66334ec9248708a65f27ec2b889f6a65b0bd44e1532b85ea2762994c2e913e14c9e200858b0a0d4c9618b8311031e04f2991c03904254c8651a8c7513354c7e18787cd0fe54c764ce89eb241230b298dc697046a1a4298cc99105fa26b212ec31704ba0c4a59ac46907b23eac59a83eaa62f27dc9848d14963f11a41ec8b1ea62b0ba482f4f1f93ba27944f084691e3d2cae36083d916554c4e4ee8c1713d13c7e4ee8f1f13d14c465128a1d182e2822987cce712d54c364dd930b85ca27b2984ca310a4e28728dbd1b703bd4c1e81581671a7d4c1614d89eca6073c9476b53019e4a3f3a97fd2fd05a9497692e89daa5fb02a401652fba30e27b497cc2e7133d4bde2938a4e922b288c48a8a2aa5eb0b8c17d898a955727f455589e685df0bbc31452f3a5e219ac4f5890d14014bc64ff890d13d123b600590a51eb623b48dc52ef8c8201f411452ed8d122502975c2e313ad4ba63228f6ea5cf002c97352e5a5ca4572973d0a51eb620b4006864522c14b960f182bca5c7280468a89d2a5c32bbc91d52cda15a4b227e0c1e30571387e4f3823313d52456513823314490f2e12182be85df3c3c2ff8fc107961f6c1e3805900b6106c1e492c30a1a3f3c76b86fb0aca04c448a80ad1c3e2e4c1968d271ce64b342e6919b0c8201f410d85b109aa4b8417783691bbe1b5c7488314a5c3281c53989f10d820a6c1b188890f9e0c3a924c36b13b53f069438fc10c5a0f1c02c805b08360f24961850d1f9e3b5c48a8e730c8208a4257807d0516172c92452df829201ca96ec2e520bd4b6e6598d3aa5b31334969c10500593f3e28392cf0a193f069438f0f0cfa17fc79283c7258619042868fcf00b2016c2b2859d04363f0409890bf247a0b6c91a82bb24f61b0444488870f9e2f7496986b725ae1b4c4f989f7182e27fa96bca3b14ce305c50c52d3a1b24b4c96ac2e913b54b4e18b831906660d8c4f750d99a924362968c37113bd4b3e0d3923ca59b18b415e820b05b14b2e659870ea593002c0168e4705b53fae17492451381225e09788971fd604aa963c50b0bb6066c92a52c586d227f2961cf25078e109c28352c186d2281295fc1db13ad0f2e2a183caa57b002c0a752bb8a720f2a95cc5650a1d4ade2c58458a56b29845378ca7994e29d2959c3011345479e85991e708021902958c5a10d0e374a957c59d09914ab6190850ea557276c4e182e1131922f645e89f6a55300ac10952a7818a44ba952ca031a2a27525b1cb630d814a8e18090549d1b26fc74689d8a5430314503529f8a7e017294eca2b08fe28ea94dc89f11322e1c59686c10e1229ca94cc17d252f05fc15f528587c601ec2239284a52b09dc38c529386022642787d2871e1d0bbe4ed898d05de280a948c1a9034a4a2a947c6d31ac53a6e19b8d150da63a6c188528da4e629c2945c0af00e54a265b689fca50f109c1e35285871e1cdc8dec27723794a0e4f782e5137949ce18089a0a37741dc15f4f0fa4e646ec37d834f06a20c74787805ca3774a0c1e4927324f24a142ff923124da15941b08f2524ee19a422b91bb214a1b3c433926f1eb61c3c4568cb116f6495c8d95283a4e649e438b9282a50b49cc13b92839e4a49da940c2dd139d49fe4f5927d85ba274a93dd24313a949de32083210a1949be005926e9bb337640055273a4ee48c41c792790e2e3c9493983c6a4f33c9428352779e4a49c293ac2d7071548de52e8a7314e248dc532527380b6407a938c2771282407a937c8750aca480443c526d8016113c7b6526b819612ba934c4cf0992136c7b1526785f62682932c9ff0cd62802931ca0313aa0a5418952619caa275a92fc85505ad497690b89f718ea2632186c2950619496e03e8388a4b31cdc3588628a4af134c49450cda19a270a018c4d100614956285923d095d) (ReplayFast.packedGroup 6 0x4314a538adb159e217443d8ffb10fd52ce56d88349833159431685ff29523064a58d29f231930662b2828d18322b6c7dc4c19844a144460c93c8a95f00dc20883f498331b3c60c94ad85ea271a60ccc192957094408b81d3009e219aa54c2ef2952513e23a944ea95352a41079078a94f0d2414694a6a953520c83b94a700ba4a7c0a28adb065209c488b802d005e211aa53c225294b078c1285411a0ee5042a4ac80929294ab695693f710f14ab61be837b27e6100433f92ad0c81528e0a693f716d60caca50c59f044e002aa4fc36d2871527633a949b87ba17caa4cc5f5292f07ac1695495953e11b40da85c0a927053443c4e3594e21b3ca418e3512f624ec4798677153e1d940aa856329232b6c43c548f8c9e50cc54d8b7e9bd737ac54d9458a91b2e343e78deb0ed61d943da8a9f03220c548748312a91745748c65489a7f20172a43c30113195216288915d0dce08941968322a90741dca3254819112223c4438b5f289a2bbc59694591852515aa3fc2a31ef9488e284942709664b7c911547da0ee0d84a324975a2ea25d2a3dc0c513f951e60058828a8ef10cc2f954758b7e16f40c4876f100e11b41e084110bd151ce06289faa3f351948c491f8a8e33dec37d546f9786392c385546d9e62392aa35c80708d951a605582bea8cf099c3205465864a0c8c0a29450a8c72d7ca269438a8c35114112834f022e20d2a2fc36106d227d48c4944499931b5c664545d85fe26daa2dc65b05de513aa2cc651068236aaa2bc6cf0aea15dc54f87650a5a0d0c37341ef83de19dc2fa5455a0ee0c8c192822503ca157415f5453882e17a2a28c22500b9513e32d83ff0a7610b2a26cb5f171a193c8b08413114d512e01480270bf151264448b8d2866221c596888f15de30a45db8b5f16661c140cb85f50be6009c21f94378d9e50dc2c35447a88a08941a781171059511656a918ca88714f42e354418cee50fe1b68708920b0ffc2164347868e2412a1ec5ff0762330c177543b84820792a1cc949003950de2c28a9f0eca50d62988fc70dcd50ce1e0864f0bd150c6744942f83721712331c53d0e66198aa16c361267e0d3483d8b79028a2e2c5e38ad504820ae225cc43f09720eb41ef542b833605b40de542985fe0c044c3542781a212caa12cd3b1385508e298852f0ec5508617e899ea83f03dc016479b800e1e6aa0ec6431bcd0c0e3b08302a83750148ae8f20a7f303649fc541982861422a0ac74f10165052a0bc337052a0c4217cc9bd05f2275aa0ac3f107e6103423754138262498aa08c6370651503e4ec940d85ba27c2a05c2e313dd5026a0391350d9e299c4f7866b2275501e385870722a619ac97453bda77a29caa02d15d0a11500ea008a1885db0e0c1bf838100160bb2a00ca090a4e283a9ffd26d15b50bb61c0838320be21e41768828a7fb168488553fb94320f6451d53f9a2ba12ca9fbc14d15b63dc4192850f22ba4a7c0bf93f5883a158a9f9c00b10f134de23f8d36a53f14ec94f53f19eee133a705d0b31c15356e385870704ca14448ae86e70b7e08ac6ad4ca9895a32a425953ef8cee1dba862c05b21894fb63a387b2a7d7286c52b900114dd4fa6639883ca7cf27549f2c2f3133d4f8e6c685f4a7c328944a68a34a7bf29944dd8a5d19b227529eec33f13a94efe9df81fca7b70da46b6536ba6d629ca9ecca2108d228229ebc9ad03e2277a95bc473256d4f567bb84c89cff39fc51053d393e627ec4fa8c9d13fd4f464df82fd13450bbe94382eea79f26ac17289dca79b295487189faa77f09bc9df53cb94e24f2617a89d6a78f281450c8a67147629544f78a2b278b0f642b8829b23394f0e2708bf8a78313742ed517993ca149c4ef45dba2f2176a9dfc26904a14ef61b589eca7772f9c4f353b983f609e29d8c47f182d2a161748a849ed7112422b86b09e1f1ca46b84c8f9eda4e82177c2ef1e4a3db47b5807700ea00b40178ed71e1e0b6c9d845058a0a323a9dad3b510b94ede2d1814d1fea49b29dac02d005e0b8c16c887ca7670d3c37d53b19db64ebe16e905ea75b082c13c52bfa57e26f28a9d15313d54ba61b589e8a11f4dc4513508da62627827b5c2ef1e1e0f247b58427095645746ccd0771b3246ea7b5c3c905de3c3c1d885ff178e423c7b5908d0952134c3618f25078e4b0c15e8f6d1dae016c0f2886700ea20b443d8077110223e43138f5b0e3600341ec86690c8a326a846c3c9095e03445fc8f6b05de423c7878f25078e4b0c89e92e911f2166c1f1908d1ec61332974c565095e03445fc8bc70bfe4abc8468867105a21ec41a8843110221f41ec8935103a20845c68aef25d204cc006862710513dae1e4908f09ba3a9406880d91e1e3f0c9a582ef178e0f1c21093a10e6a3daa847c2ef07920ec484784a91e4a3db42ff8879105a1d4c9d3c1d30579423e84783c9095e034406c8bf905de3c3c9d3841b1dae141c2b2887910864ea49d5c92911f14ea641a807700ea219c01792af236635dc0748d3110f9423e1e48f0f095e03445fc8f2525863b5c9a885650b1621e44338075108620d44408d7701d2423a9d3d0771b8201729d2cc290ee14e360a5858f0a154aee23483d91e35433e77080c5219d0bbe95d82ef07924e349d283c71e4a016c21393a309a6141c76b85b100fa19fc8cd490380fa240a9d2d2bb05de)) (q (ReplayFast.packedGroup 6 0x53e2b2814f039e209c8ae918b2809209e0e7863d029e1594413518b8a0e0ffc02e81431059209e2ff86c111122d7c52f88271db347ec944482785de513c94f805d283220b20e7c14f05de18f491785650c5a080434685ff104e073c47b893f143228ac502804f0d8222244438b8d296608e456782a5052a075c42f87e11d06105c42d8654959f28ac50c8a67009e1b044448b8d296608e44478aef0f9e2ccc1df8a0512fe24fc47b868d09de2b3c52a85750aee3af470093071cf13af635d84851f5e07140e385f50e0a19dc18c83110ed2056c75e4acf94562864027823912fe23dc34684ef0b6a513ca34805d082e055473c4827a2ba501428383ff0aba12ca0e7c5ff0d8218f40a7922f0aca17fc444888f110e2d7c5778b2d039e209c56785111db252da567c6e7114e08ec9da482785de1594a27929f00ba50647dc41cf829e18f49178565039e209c5678ed98a12141c0a1918a959f17fc1288acf1db2149c512891f12be235ca40540ba60e1daa413c63d245e053c4448b5f0aca144441386e7065a502c1ff94b4a817143c942c0ab057531e60e98c78904f18f4917888916be144437385ff029e073c45382510676193c11d8acf0aea15dc4438b2d111e2bbc41a8021101e1f5c9d2425193f6233c48b8957290227fa0e7c2ef0aca513c94f805d04a250642b282ef289e01740aa929f110e2cb444487cf16be1424098836901160ccca2c8d3b0c9e0c54189825f039e087c3da880f0fae1daa128c5652832209a0a7c2ef0c7a48bc2b2862d0d1a17fc115814f11ce25bc52f89fd04a22934360888916be3cc4942940b139e345464b852b1e91502e944851124454a16a1b8a5e84a327f44b788e704561a342ff94bb14461b044448b5f04a2273c68a8c97068e14bc7a4425184a2530441642518a224a220a7c63d0aca18b412894bb029e4844a6189d710f6502c08284cf250a0b52a61c1e310f652fe06882bc829f159431e825105de52fc284814f015612ca0a7c057029d4ed69da86e6a97f159431e8251297608ac917862d0bfe1444a5f86c11112223c4438b5f15de2cb49b693b5914e193ca6185750aee4ed468a833b13a2253c463890f27494ed646793b4a98727ec68a89cca76b270c48b8957276a27faa5fc5110bfe078c360888916be32346698511231952ee02d8539169a4cd491e904c84a3015c31e856504a24314a5d92110a12141c85f93f0a97717fc360888916be50de862862d051a016c95e85090a0e05242008e7329754af6a5b918ca4eb3a0c42d4251a86e18f431694bf051a015c2b28fb90a124c9c85f8149257a39cc111835904a2082c93a8278829f01cc0a78508a97f078c2b2828d297e53060f1850901560af2a5fc02b295f00bc1095437845618f431682010d1a17fc288943710be3584a5f485f91ee24fc50c8a2b13ae0efc02786c11a7e075c444888f090a120c3a38e83166631dc59f885f0eba128c32a80bd295d52fe2889362a86f17fc6b084ef0bfe18b4100863d245e08ac2da82a5286e51a647b893f12fe299c50c8a2b140a0efc02786c1129a34fc444888f0d761f3c5778faf038a071c2fa8705088619dc18c81910b0d50de0f185b5051a08ac917856509de32341288223231a51a428784010016060ca2494370d8151265b689fea86f50dc5b689f4a86f52f44478aef2896221c5968c2911122e345db8b3f1666229c32783bf1eb250dca248b82a97b2db44f9518d96da209a31ec5650bfe18f4321865d29161b044448b8d16be4634a5cd4b314bd463632188a70a224632a59ca19183a28aa6f2c1770bbd18f62b2862d0bfe18f452f86cf1bca522ca5389cf0d8222245af94b29bcb18f431685650bfe1b04444888716be2cb46f289cf11122d7c52f86cf2967304c2888adb1059379652f86cf0aca529ca5491fb23fa1b9c196918d1bca089c416814d0a1e2dac8818c1987fe05f402e463d8aca18b42ff863d1832522ca5394b914ce274436786c111122d7c6098511296552e62b2948b294e0a34112805b045652e40a693f7022e143c12584010e6e11dc35891bd1ce6440c1be80cb03fe4c8aa5ccacf10ba00843eb880f10f615d42bb86cf0d822224447888716be51345778b2d276b36f49d24c198aca14e456d918d294e3ee231ec5ff18321b044448b8d16662d7c31e8a13144a299c97b83bf158e1b9c24d84a3065a02c424c81d31ff70acc15f89d08c7b17fc316856518321b044448b5f1ff618f49da918ca96f21fc2938acea76b1b044448b5f0aca52dc11394b90ac60ffc287814d20d64ed2a5cc17d028a14442878401220621747dd887aa2074fdc881800aa96f1b044478aef289622245c68bb70aca52e4a5b8562a97305140bf83288c7b17fc316856518321b044448b5f1ff646342ff862d18321b044478aef289622245c68bb70aca2d7c7fd863d041e52e4a5e83ff05720c7c28754bd80ba41dc0be82c0a96b40d402e4de5a236045c19183ff06c2190443d86691bc918f62ff862d18321b044478aef289622245c68bb70aca2d7c7fd94b9044e306439b85ff0c5a1b044478aef289622245c68bb70aca2d7c7fd863d07fe108c28786b10cfe52d231ec05d0c7a0514287463d880218f4a5dc47724b152e62b2911b296f0ffc320867f0d02143ca5ac14d02962aec852880f2901446e88d805c9ff7) (ReplayFast.packedGroup 6 0x3d6411c9462a5370d1c0eb87631d061f84915c2af093d05ae50489c512b6246c46986cf16be0b24a31414f817217fc0a7922f02d61b044438b2d25821c2a0b5c14f245e02e42ff922b02d61b044438b2d267e1c2a915c5ff159f06244fe47c5965a09fa0b5c14f245e02e42ff87c51a422b3c3608889111e221c4488b8d16be51345778b2d18fa2edc614944b0e164c3c0b58a2113ea3b1619c946c82d71c2c5c6816b18392b3e3e2814f245e02e42ff816d1d8a01740aa8b671a421c1c3858677159e414613f89f4959f0efc02786c1002a22244478b8d289a2cfc5778c1d1eb2512c3288e4b159d3b165b3822b245e3484383870b0cee09fc5674c0d9c9614c419d936c959f27d4467891712ae1b04a3188888f8b053c05c85ff13e606265b3827e82db11d4a2d414f8d1a17fc0a788f712fe297c50c8a2b079a0efc02786c104722224599816d0d6e2b1c98384171cf105b62ff814f143228ac360889118fa221c5968a5f079a299c027823912fe24fc47b80b90d1a348438387c50cee2954740865510b621843b7876b031241420a7c0b90bfe1b3c0b6814f142628941df86c1110e2cb438583612906196c177944f106a4bdca5193e082db1b3c2ff8a230d82221c596870b06c2520c32d82ef289e20b452694a319ea28ca0a7c6cf017217fc0a78d210f8a1b04444888f110e22445c38b8d16be51345968c7d0e162bbc3838265261e2edca25816d1442342ca2c801c8f8b17fc3608889110e2e34596943d0e16513ca3e416d8bfe1b3c690804f0d820054444888f110e2e345778b2d183a30a4a25870b02d71944a31414f817217fc3608a0912b6246c367868d0bfe2224447888711222e345778b2d18fa50f46148bc30e160d84a41944f280651d450740b9829e29c42b2816d0f8a4a6c05c915d280a141c1ff805d028621e205cca0313aa1b3c52e8a650c5a285c4bd893b11e615942ff822b051a52ec52985750aee48ac44f8c73188a02e42968ace817322643e6889f0f86228c52985770aea4cf41158295066e1b3c532897b127623cc2b28acf181a27b47628e71017206dc01c82b502d6074c09882130a1e2dac0fd8e471eee040c43c4c0d852a0cdc3678371181a35f4a0b867702b201ac15a87b5045948ae2ba89d514060a54367897b127623cc2b292a50a2214ac284946d274a04c491588aaa53727542b2948b0cba4ab492247c582da15943e2915d0a0e4b0c1ff94888f8b053c316856502da1dd45018a710d9e29745328a1712f624ec47985ff0456197414694bb03c60bbc529933d0aea15dc8e98039133e1f1444f88a318e631f46228acf036e4d9c29685c50cd23a7622d9258959f1d8c725876f0cee4a6a3e2c7c5109f14ac32788a68f8b3cc42bb857512f624ec47993a50ec622b43b78cb10cee4f8a3bad3b5291505b60a78a710d9e29745328a170bfe28a41df8acf02da27543ba82c90ca24e2a3bac8f3127625ec50182950d9e1dd444f8c73102a1e7c6228b0b090a120c0eb87470ece14c405f8c7a8eeb280c14a8337077e4db429787750bda211442787e10f8a125c15a477592f60d1c47987630f5e1e4c14a8337077e24ec277877503ae2044741879f0fa209740c88e9d027905b60a78acf140628a4538862d142e2974532897b127623cc2b282010bfe13bc15293ef14a605b40a784ef0bfe18b410088f3127625ec5328a5d142e29c45148acf14060a949f78a530aca51a471a53ef877e523c29390170ca252049d2889f113231cc40a8cb10f9a4fbaa40c3bf115a22ac639881519621f3c9f7cb0b27de126a71ac2ef253e38d2a34c14f159e29c411582a5140618b450b8a5d14520efc3678a6512f624ec4798565040217fc2778cad113e2264639881519621f346228b0b27de126c3cf8531054246da9f7c6cf1f5e120c0e281c70bea1c142218abd03223af2656ca03195a530443c4acf829e28a45388a1714ba29944bd893b11e615942ff8acf13aa47ac9f78a5282db1a8c352865d02da37129f7d3ef296147ae1df85750aee523c293901728d2194444f8c73102a47aaa34c6cf05920d1c3b1876f0cee506442988ab286f17d41308708a8330efc5c68b3323d54fbe4ea8a1714ba0efc367897b127623cc2ff822b27de304c44f8c73102a31148f54c398946126c05f8c38a7df1444a484acf829e28a4538862d142e29745328565276a2b3c32190172962294a567c62d029e285c52e8a29077e29c43678a650aca17fca548a53291e149c80b8651159e22b44558c73102a2d7c58584a30dce074c9a353b58cba529a9d2c6cf0aea15dc798946d0ec64fbc384518b844a045c43c4e35a89e0174a0c88788eeb0efc1a381d70ec63a0c1ad87e105321cfc1e9877508760fea567c5652952294c2ba85771c6a0ffc413d4930a1d18f61a48fc08673194419c8daa879b2fcca5941cf8ebe202401b9010829f15942ff814f0c861a8c352865d1b8a073c1e68a5f144605b43608a4d11122d7c5bf41cf829e196c6e2865d0d4a1a8c321863d245e159431682010bfe073c1e6d15d280a141c128c16f1e4a12ca0e7c1550aca0f340b686c111122e345af81cf29661b8c64b9340839f1b044448b8d20ba221c596888f15de2d7c56782511b561b8c19c9403039e307451041cf8aea15dc293852b144a247c4af93a482db4a7c2ef816d0a11))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2c4868fcd0cee1dd43b4881d10761e3473685bf1d9a06dc7254679823605ac501834714a617fc50b80b914e21b3c5328a5d1a4225ec49d88f3029e124c27784b70cf209fc45688ab18e62d7c3e78775287a311419c8f310ed61d343da8b4310a227525a1c799052a487ca0b879f014a04f42488065000a087a428d42710f11dd65c68b5f188a3b1233cca030a22438a0b5c11b068e294c2ff8a17017229c43678a6514ba34844bd893b11e6053c3ba88ad115631cc6588b5f287a3114428816b147232a45bd89d50cee36f416487630ede060c43c93ff12062b6a0b5c11b0cf2053c08d8a710d9e1dd44558b5f10a205ac33f868127e606b48f1416b86c218b40a7811b14e21b3c3ba88ab16be17fc428834710f2053456d906f1eda2dac93783ff08ee0a2c0b59259283a2752428c51122ba1b9c196918a8eeb0d1c08d8a710d9e053c05c870b06c221e40a693f729463dc4481915d27fe2d0c0d58ec709d612b21a3c5ff0c5a046c50b80b914e21b3c5328a5d1a4225ec479814f092613bc2da816d10a228e41ec8347140609fc45688ab18e62f846588b5f0f9e50f462285f916f607ac33483391c6a305c78984c313aa4a9435d80e315e614cc4f6815d19d22f321a3c62d0236053c29c816d168605ac4ea8539095a137c9f2411b817217fc1a38a5f0d9e1b044438b2d0e164b141a380b90bfe1a340a7811b0eea356e17a89ce8237297c3678a1114b224bc4b788e70b6a214451983d91aee1b044478887167e2bbc5968bdd15661c2c5e18f130cee064ca0a87690bf21e34579811b1d990d1e2ff8b67068d303613f89fe868f443c606922f01720d1c0a785ff0d82224463e888f15de22245af8b8d0e160d842ff933f12222edca25943d1ab64bfc2594d5b8e164b0498785111ab64f32887cc0d245e02e40a7862d0bfe1b044448b8d02da1c1c334943d1c6a406e17a8e9d84fe270a71ac539095a12cc06c8dc500ba488c14685ca90a314e49a88f2510a130362ff8b67181a1dd40a780b90bfe38d4360888717ba406c35b92d71d3a528c43d4e9d981a38d405c85ff0d82221c5ee862d029e1dd480d86b725ae224463e83610e1a19a474e887b15b641bc936837b1fd53a7652a851122ba16f432e828d1d39406e385836110f605349fb94a31ee20c94481915d27fe06ac887835e9c6b30343ba8347029e02e42ff86cf0e160d843608889111e22445c38b5f15de31f4a428b431c6a406c933c2f513a1406e367870b06c22d7ca4282f506c221744e4814d1eda35dc7b883ff01c6443c02e4e358d9e1c2c1b094a3106a1b3c385836129461c1c5af9485261e2e3413285ff176e512c5e1885d059212b436784d51c6a3cbc1b7876e9c6b0bec4cb4775829e02e431685ff276a1dd40b5915d07fe2d0c6548f6d1dae12b42cd86c1098e21ec03a802f110e1b3c16b8b2d17ce417a606c347029e02e431685ff02da05ac5b385391686303471a48518a72214271ac9d70a7212b426f9266981b14e45a185ff095a134426f86c1111e2cfc5778c0d13a20bec4cd4c0d8d9e1c1c38582650b6a1a342ff8bc31c6a30327bac0890106258c1ec83f29c6b0d8429c932725ea4cd49664cad87b224d2606d44b129e27244c483d91aee064c08d941496870bbc7928f751b8905ae9da816a868f02e450c83470d9e2194456934d0e1521962ff8b42868f18b40a78347079b0bd44e24347a76a45740b583ff1eda219a0b5d15d2906446c02e832127f25044177414f817218b42ff84ef029e23cc49d897b14ca297450b8a7114521b3c690816b13aa0d1c40e88ab0e160f34430c27f1405217e0fd8e46879b0d8451483cd142d19e6a518878868f0efc5c68b5f161650cc164834703ae1d8c3b3835b1d060fec3f282990e8e0f4c3bd416b94e228a40b58a030cf222ac13f46799452280c2ff8a17077e2e345af85e90c8609fc4568be1276228e433c8a530a4e438a33cc589195a38d20b5ca710d9e285c0b5881d11561c2c1b083cd90f24ec4a518a3882d74ed42ff8a170d9e34841df8b8d16662d7c58594330bd2074c11c816b115a2f849d88a39079a294c29386e7268e128a1e6c589296105ae367897b127623cc383870b0cee50e20a7c0b90c5a080434685ff029e19e40b583cd1422297c51189fd139e1b0417d8889110e26645af8b2d17ba345448693b123f6279c80d8a32879b48bc33c886111ee24fc50c8a2b079a28144eb804f04720a5436081d710be222420b87e524ea1952430d22f10c23484432891f12be235c4fa89c70d820a5419b8889110e2d7c3e087cf289a2cb468a83390e163bac72587b102ce057415a81d704b921969178d21077e013c36080151112223c4438b8d16662d7ca268b3f15de2cb460e8f5928961c2c328929b181a270a430c8d31236256c4f98a09138a1b04444888716be51345968339068e51ba33cc97311d6284c52c8a2514ce274436786c11112223c4438b8d16be2cfc59682c9068e1c1c3858265188a1d8c4328679088210dc88e416b8bfe05ac5088a5f14461b3c3608887165a2f743858361276228cca51882c82d7080434685ff02d623dc49f897f143228ac1e689d7077e013c0ee81d710be105c32a885b10c23a0ca05416b8d9e17fc3608889111e221c59f8aef165a30a45e1870b02d6512ca568b8d176e1b3c1df804f183a) (ReplayFast.packedGroup 6 0x6244ff42b38cb22f1c933401d8bfe046c32c82ef003a1bec37984b30d4e05ec3608887165a2414a38805d069e406a00ec6dd0d1a17fc159801d0d6e1b5c467895713e627d436083bf009e22249838d3f171a118c60e401d856617fc2e386c1110e2cb400e90508b8f17fc08d85c6856717fc08d82b30d8222244438891171a2ccc5968bdd18fa4c3c37e86b70e024c442cf876907fe3db443f476990fe49b41139175022d1c0615986fd19921adc2ff8bb70dba1a3470087010cb22f1c1e64701958e3074585852911351bf632c82ef0e160d848fc855d87fe10b435386f285671964399816d22ea1bf208dc51115aa150c28086c11112223c4438891171a2ccc5778b2d18fa1174159870b267e2edca25811a88bb0d3c0cbc2250651053e02380b90c5a17fc0a786c1110e2cb4a23827f13f9053e2ff814f0d82221c59694611819053e2ff811d0dba1a34a2186c1111222445c68c7d176e4c3c22e86b70dae33240a789f313ea0efc60e804f1d02065a0a7c11d029d11763608887165a1c2c0a7945f003b1b044438b2d0e161c1c33b8bc3112231f44478aef289622245c68bb704fe27cc60e804f04720072159c6d713e62b1c4fa411b8a7a2b5411587070e162f0c33b934d04fe007698789fb13ea3a04749801c808f02e408d80472886480a023c11b14ba299405c85650c5a011c28485071eee21e405684ce808f285c2b2811d14520efc4bd893b11e608042ff84ef0a222b5429e822b14a615d42bb83471406011c1b481b78dae1c2445688ab18e6205465887cf0bda128c24d85f501361aec2418ebd038a1d2415980bf0f323a9a023c56515aa0d1c50186d7023a28a450b853d14a615dc2ba822b0a8e14441df897b127623cc36e82010d1a17fc38286770ed21d3c0358a9f0f321e0c43187b50f7e0a140db87d10fa631cc40a8c7d0bda17a4251849b0caa026c72680471502075c0dd80c0836f0d1c501822b142e047451483bf127623cc2ff84ef036e275414a832f08ba0c443ec821f00020cbc18683a3037204f222ecb8d0fca3f142f64347869e462a08dc0b90c5a17fc08d86c111121f3c1a38565288e27f436b86590a0e0ffca3889cf258a11721a3c6791ab5046e2b2811b023b196417785430a12141c37d84b307fe157496f834f2479046e2ff865905de046c08e9443241d04762ff86c1111e2bbc59f888916662e3436e868d176e510c1308f75023a1adc3808cc916f628741df804f183a38040cbd30711350476a2185ff032e047218cc9fb052a2732130ca0b0ae2283a08ec6c111122e345db8887165a223c5778b3f0aca196436e868d0a0e04741a383ff0e1217cc2fa8f7516f651c4a2f8261139228c40278f6103ba1dfc4068b42832f510c2ff85110d820c641a3857114420efc4a6411b8aca196408d85430a12141c25684b307fe1354a388918823715940cb8a13144a046c52785770aea0efc2b2946113fe1b5c475893312e61b044438b2d11121f3c5998b8d0d1a013c60e82390eea1c24a168eeb13a23a240eb8eaa8eeb1b5c49989730aca1c14434825304be1dd4284850708024b7c7ad477583a6144469f84a30d7602c4188832d1ff5065e2b286c111122ccc5c686dd0d1a2edc0a781970d6e1b5c4f989f512ae0efc0278ac7183a4c1c231c4171135065e2b286c1111e2bbca258889171a2edc4438b2d167e12dc277811b068e0c6408e87090be617d40cb826128be10fc23183bf009e30747ac81c504722a7c7268e891a7d04762b2850707fe1964a38850902621b041a3814f111e2bbca258889171a2edc59f87cf0dba1a3438284430cee1dd42bb8ce9077e013c60e8f5904721da43a78a9f1d121e0c431811c99d3142409889f5061a271a5a1ce8902391dd64fd830d13990c6636083470aca053c4478aef289622245c68bb7110e2cb459f851106321c242f985f5032e098421f945f077e013c7ac8d3f038a3f7a231c96b0b0d0c6656a828d0a221b044478aef2896224463e865909de1c142218677063215dc2318491811202142e2446395aa08ac28886c1111e2bbca258889171a2cfc44386dd0d1a13bc3b4874f153e1e0c431811d13ea21fc0498679138e0a543f08491076a0f4c2f483eb08c6195233ccad50a8e06da08ec6c1111e2bbca258889171a2edc4488c7d167e2ccc1df804f183a34fc2518655090a393402384631502075c1fa811d01810c6636088890f9e27ec4b58a210b0e0efc02781911a7e074c35d831306320cb488443478aca053c4478aef289622243e788870cb2256c5078a0913e615d42bb83470a0e0ffca3889c5052a1f8422e870506e617cc3a787f109711176284813106190d1e4f98887165a151c56a8347269a1c221a3c22b0aee15d44ad888f15de512c4448b8d176e221c36e868d0cee1d3c54f87f110c606dc4e282950fc212e472685f9038a30f42f684150ca906de7bd8fc082d70ba44ee414f8cb251141a7828d044a52ac08b887e823714f43998d78817302e42ff814f023623cc49d897b14ca297450b8a710d9e34841a38a5302d6280c33c8a3907b206dc13f88ad115631cc5f08cb116be1f3c3ba943d188a2dec26183391e6232a433b876513aa2a7c0c6921e836f0f64288915d045606dc45688ab11622f846588b5f18fa2dec261936d0b7e19dc0c3845c836f0f643678d210e0e)) (q (ReplayFast.packedGroup 6 0x8a43168aaf2072481480e85a3001642b48c352058d8222245af9039240a002c1c29186a40b168c88b5203869608a480d801d124a17fc31686c111122d7c901805d06ba0ffc9bb5203924a078c8f0c2bd019240e695e887a8d4b11fc75b91fb25ee149c9a0896b1aae1a921a5c229003a478402c834b028a520c7fa8bab07064ffc81c51e18452007489193b50c59462e06e82baa2470bbc33e805d07fe241493b86a70e3508a600e8229124b1c9454042298a22406c00e85ff045228ac360888916be2db44fa9129124a13b489149258cfa24946b8871b27fa41ae43f838300154146005887e924b431433e856307fe21fc3209051019205349fb80af044e062c2d190b28453406c00e85ff0c5a1b044448b3320d613b48c59129218a17fc360888717ba22245af8b330a2219f42b183ff203e190480e8d910452159428090ad00ea497449280af016231845b68a3aa31744a4891d0c50cfa158c1ff8641044e448c1c1905127fa4a8a891c18b203a15942d1905500164ea2835d12320d605f40bf817905820844097812709ca45de07c802ca0d7431433e856306ba0ffc15c82bb0c8241ac8205123a24644a60be906ea2474314288867d0ac60ffc211864122460af415c80b101920c6c6308d911101448e107820b04221ac46989051203a36442d18f8909ca3472887c3ff225144265b689faa0df05fc15d506b819201d2828c71520d6143a80dc01d1ff71cb433e8fdf8b1a1c6212acaef10e619bc2fa82550d253c66337868f1e322a7a7e2c0b707293d867e784b29c1338241ef4eeb95621524763cad30ded3b162f583950bd13af623f8de49d57089408b4ea78a8e45d437a4e5184de07fa6f2c6d7199239426d1ccb3110533a60a6807699931b5c71747ad8cd6275449d88f314061b5c1b482951a7622b44558cb10f3e1f3c5d68883075a498c18880a50396096c3a587ad05ba07e261dc24b048e084a606c3ff22e92f4e06a8ea48c6f051431b911a96872d0c37d4bd1869a2f1c5a1c2bb01a62ac2567ce6f1a0a39ac2cd859f17352a06891908092eb45348ae486995da0b02432cc7513e1218e1198a5090b722d49d0480d809620cc29a401d803a18a23ecc2f513a51dde0ba817705751dd64c6936513391bf64c68b6d1341198e513823314550d1e51b82331475007600e8a7326561dd41a385430dfa057c35182ef09661aa440682b7284e035c01c94ae868f00745308a1b14e628b42ff83470eea198c52b86c111122e3460e868d0dba15944488c7d1d02013c11c88fb13063a4c73c46638cc64caa3bac01d143629842ff8a7514e61dd43608889171a3114a1e889118fa2d7c1a385650eee216c5038b6d0a221f64995485b8bfe00745308347101a1dd453986c111122e34a1e885b265521863588edd0c81216e2ff8a610aca286c53986c11112224463e8a75171a31143bb885b19524ed48ae485b94c2159450d8a730d8222244488c7d14ea2e34622877723a64aca3bbcb5f166629cc52b8a7511f6260c51685271d260efc17a83011f0a1d9c90284a30f0212140604775901a00741a3858b0b1e46e41458a1b14d2162451e83d914e6159453085ff0eee1b044448887171a2f74559943d182e19a4754932b269612b401c85cb0c861dd232ac59b0b3e1952406c01d26711dde2c5858f237213fc29f80b9253d1dd6444888f171a2bbc2f58da324411c062e387628d4b1f9415082a3171a50cc298876306b61dd43bb873e8b8f3a0c8f0873e868f0074539932b0d4a171c00e8701068d1dd61dc84950fca0a8c150873e8e0329cc2a38f7b26551a962e386a50dfb1bdc35186fa8d4b00745398ad526563f0431645c7803a29cc53a86a5113e171c19686fd11e21dd41ac936d0dca144432182ef0966035c95946fd94e61bf49959077083a2f4443a45c78d4a227c00e8a7514e6171c3808a070116190c3ba932b05de488a3ecd42710e91dd600e8a6114ea1a9444f8a0701161944327833311e21f44539894311f6260c2ff84ef145a25243b187670f261e8c3168a1b04020efc02786c11112221c59987692536077a3b4c0010542071c9924701803a1a9444f85c70dfb2b6c43a45c794ea14445b685c7140d1a9600e886514e5171e2e386a50caa2f4c43a46a582961a940cb94048d4b052c19281a910ea02bc287817d27e919568dc8875044e045a2e3d29f044a045c43a455d808e17b2231c6a51bca2e2a159c2710649062614a87e082bf150c5c9414f971a50f208ec47f13bd02e66e286811281011e14a81d7283230ec3f2401d81721b7434685ff0cb20bbc023801d14ba285c08e814f14061b5c0af8189115a22ac45887cf18fa0d1c4ea82b3145212cc1b4830d02620bcc43c899f25fa3b1a159cc73077e2c2c15985e8868f1964177947121021a9c48242b3847224ec479829503ae1e7c741847f10b628e432a85891d02294a0c4c14f10c1057e2a1815f1451053e32c82ef0236157432c811b22ed047600e8a1714ba011c05c86590bfe0474514814f14061b5c0af886111561f3c284850702620ffca3889d506d20c320afc3bf12f623cc36e868d0a222b5429e822b14a609fc45688ab1162205463b8c7d09463a042df815f1cf1053e1a39444803b011c05c85ff029e0074567811b12ea0ffc7b6882c82372b54280845c803b17fc08d801d0566) (ReplayFast.packedGroup 6 0x41962158506a0730e0c7fdd3f700e538d651292f7289121462938a248eb7066c91e46a382e20d72332c6d3282d072e28484b3034a48f208dcad50cca419200ec1cb023600743ad8ce510a21a8c6b84851844e1a141c08e350c81209e672838110f23f7c9db475b803a407400e811b03960e041c193f30d3b100441341cb823600740e5869d1a06408c672469d823600740e587250d3a3394380c7170d4f09c48af84ff17251a76681801c839700747fd811b14a6280c53883330da6299452e893b11e61a3400e85ff039628a429386e7113e22644518c73102a2f846588c7d28661a748918a391f5611fc63083bf07721f8458b809905420a6c3a189ed10121a9c3ad469d8bfe29c45148a030da60ccc52985270dce227c6399433114631f46588be1102a226449d88f30d1a1a743808d9114723eac23f8c61077e0ee43f08b1701320a843a188090eb711b480e85650b791c062ff8a711452280c1998a5312f624ec4798361142e1aa636985270dce227c639943311321f3440a83bf1616405c24d84a30ca21aec2418313062205640e387008d4f0e1c1c293fd27e5072e08d8a03003a19f40e58b4f0e36046c00e8ce50aca448c51c8a650bfe0e144f686a7103a214c50b83d90bf20b1c26146a782360074672827104d6168433e8a7116be022c32188608397007408d867d14ca443c42981cb0b3a1c54672862d14721aa42ff8a1707b217e40f582790446457435341cb803a1d6c08d8a710d460074887885110a60bbc5329039039618b2911c38527e5072e8ae8879147217fc50b83d916f617e413181cb03c652fa0e5ca0313aa0a541b086d3127623cc288915d254a3a6c1158879113e072c049879f043e12249f6485185de046c91189d510a2457443c80d124870af40f18894a4470bcc4cf8e712485443e35182ef0cfa280c53883330da62d7c3e78b6d0a22488c956871519ca21e435389bb05e2509c4ea46a78d4e1a8c177890519520d6488752ad85de40e2911c59d1b221424911836128254a8e14d87e4a4f325cc7ba895aa2af0dfc8ca9156a4eb19a48d0526fa3c22842936caa30bf149762fc82cb0fc1478652c8a23276228ca0c4ca091416271423f8188a31f27fc4fb89f3242e305a894ca25143a2dec50451238b3a480c9fe901d20371a147f5c2291c153ee61c2871a9bb30e1c85242298b3a06a40d293f10a1d046e00e811b0d46376433e82290e32168c2d0871b070201ba6ecc11b003a19f435192030cb2190c11485ff0e32159436093c9166f22245af808b13e6221c5ee888916be27fc4e189f71bb22a9a38fd2790d4b3fac284411b823608a400e867d166e1a9480d871f1f721c6238fc67d0a7245742a0871f051a1ac2352c01d04522cdc89185a30b1a1684352867d0c5a11dc358828b00dd448e00e8b4f166f046c1778229003a19f42ff87250d4e2cdc1ac862d224616842d187150d8222245af9129120a01bc887c075221e017406784b2a21f1aa48878223275944a62d185a10a22457427f92ed09c9448e59b811b05de448c81cd0390a11448e114801d0e4a4f242ff8229166e1444360888916be4d82272c00b09c9443e111918ea0734b7c7f5d23d09652cde00e811b04522cdc38a8fb91fbf45742808f70966f1d6c1bf8fea8e3f2d3c2d084768d4b016402d91e08237406c00e867d0d4a046c80693fd0fb62b542a3828d08ee1ac208dc01d0cfa1a9408d901b0bfe1b044448b5f0e3e2d3c2d085a32072002c14586b110c211dc111910e8e3f007433e8fdf0d4b046c114801d0bfe13bc392872d0d822224447888711222d7c5778bdd25361c7c80e85650b3a0d2c9568b372252448c9a091fb0666497432886a5295944a653393b11455448ea24935f1bb31adc60b471f803a1c542ff822902361c9439691230d8222245af871f1bb1448e360888916be19f428890c509ca407c89383ff0a0601740be80af0352479c38fc3851fd5046e00e867d22461c94894871f02361f6a894c7250cfa17fc1c086c1110e2f7493651238452007433e85ff22461b044438bdd0e3619f41c0926ca2471cb48919129203a3ee69db8fb8a25337741918227203a16842d1806ea2471cb41c083830e2a448c9ff8fb8a24737747dc8d67829a359c08b501b845237b26ecd01d2072445c6ec4e358a0a4072114c2291c6a37141858f609c6b08a42ff82ef0c5a1b0471a8f6180ae4fe271ac2ef003a38d402d83ff0a82448c7b04e358cfa01749da8e35203632a42ce9222a037078c9da888916be249428894bf09cb463443d42298bfe0074492901b0cfa08a435192030d82221c5ee888916be2e3432d8dc50c8618b4272926f22524a6ca5c925d065a4a8c901834b0e3215942d192ad01c649d40e08181028640e293ad27502554ab66bb8e9714494a8e0669038a5372864a0194bca25344a46e25277825e49d610882c0a4df19f40a294831fea49b61c192030e324ff42b2800b23663d6c43f93b110cd497637486e50da64d0292cc5bf221148160459340a407167438c51e1a21e01721a5ca3b26122db44fb42298696480c114901b003a249433e85ff155e4814360888916be40e406681430a12143405785a30b3a18fc005828b10c21c5413c90ad0416478408652058bfe1b044448b5f2072033444a52038bfe0074492901b24061b044448b5f0696))) (q (q (ReplayFast.packedGroup 6 0x11fc4fe86d30e0a296c2ff8a61142235be1ec86bd9a6a33142c2866b13fa1b4c4b7892f11ce4b1419990ed1a764da46b7864d0c9622b4455853119621f3c3b185fb1fa60c42237d4a9268e1c142ff846f1f861cac58487190cd21a243438ab50712060c8738645222e48e44fb86bd13e548e632286d32472234c48d895b1416277405383331b130a046c452398c8a48e288bc64513ea4b8489450e7940228dc90c9209133a27ac3698c2d221e207255ac38704ea4f8a237d4a90b6a1c142ff88f1257e492c51b8a6f126e25dc5139219142a482488b83bf192627ac887829b103a214c4558dd723de2dec873864f08de19dc55a524b8c8a08cc51692391435445e382945f295217fc51b8a27243228549048bbd289e445c00680f701920b5c10582bca22f23c401c924b2522445c058851118c22ed495e524b871e07ec16b8c3b24964ddaa27c2d501c6513aa57c3ff0a76141aa55d14b0dc54afe95f8a06a9531c142ff94a9292f297c51585e594aa28ec23f8a6d12fe24fc47b8a19077e0f6423490a726ba1fdc2b785730fea1fcc5c68b0d161617a45bd82390bc9434e80b949721a552a638285ff28be51b44fa89f313fa0efc59a546da8da284452d8a23149a47ec51983d908fe11a4944889f114620546a58be118fa12741f984c10b8a02c401980e3022a06c40938998a94f002c416546da8da5242a4bc29b13b9524651b8a3114162874a3ec645202d51b63698d8f220a19149cf9463941e48e691c8de8a20b285484783bf220a4af26c7ca21144e2824234864507b2022c44f88a118e6352c658887317020fcc2fc8c4b03a600cc6c7545f8e0a18aa9cfc527257a227c63988151702318461ac1d318694afe9cf8a008eb71d6c5088a5b144629348fd91fd193a28ca3adc6ff068e198c1199371142a482c5614705a68e189c01d8bef0e0a27fc4db92bf0eb61fac062938913d2225ca2f52bf8e0a4afc9a3862726f94afe9a387050c4e26dc95f8735271227a4583945f85d6266a95fc70514ce4d1c313937520de4d1c5f78a6913fe2c6690790e28e0b4d1c5f7862700761c1458c875b0fd64a844df938913e2225c17589a296334d1c5f7870514c229d44788a071436189c4df85ff145a2c645c88ea9257e51b44ec52bf937e4e249c84b19a68e2fbc3828a61143628b41df8a750c4e26fc2ff8a570a4e2c644ec81db05ee4de44d182df147a3ad44f84b19a68e2fbc3828a2d14ea295c2938a071436189c58c889f16d92c665168a570a4e29841df8815094602c444a4705a68e2fbc3138705140a286495f875b0fd628ec1ec8a55137a03149c48b1913dd4afe3828a2b268e297c50c8a0517de48bc31385ff28be2e4451d847f257e4e2494152bf93ae4afc14a9462a8bf1c149a38a0517de48bc31380c5271241bc9e34705a68e2fbc382875b0fd648bc313947d13ee26a44f989fb07b215c4a2f948da7124e02a2fc9db28be2442a3ec03b018a4e2444b88e0a70726ac17e898e9dc726bc17e8992912f035c27088968fd7134ca234705a68e3b8c3138705136a1fac31389b50e6a4e244f382eb160e2662382d3471dc62e445f7922f0c4e51f49c186270e0a52264d5946f85e22712382c6271c4e391439a86270bfe0f6423f8c93160e51bc38282f3134952164ed948185ca26a2a3ed3470c4e3b8c9c48735160e2382a3ac7b90f6d1c1623f83bf0bfe344c3fa87f3171a2ccc6648b0d17ba2ee462285e918ca243c4a78b7b03de305c29886e10e0a5232a37c989130e51b614a81db28c71f844228b0a977b0efc15d82b90162074c5de545ba3fa438a771cee3268e2fbc313945b28c203149a38ee328b651845f7922f0c4e17fca00938906d25074199946928c611fc9b75401a8020984871546986660da45f2946391b6258c49186a914392f961ec8be4a8c327dc4fa89f313f64d04a1c541d936628c451089e507b211fca0e4b199632517e6598132a8b74d1c5f78627288e136c8379453818a5042837d38920de3ddc287850702e643141ae81e50571511ea2384caa0df133c93491470a124bf41ff906f0ac53b8e9a38bef245e189c473892f142225bc4fe8a4d23f6514c8fe91e1103a2f845af883d115a342c7715453936a4d1c17282fd13ce3ad44cc5389a7122252a1cc57115854f06599943918c91d6e29c8b4d09ba4f043ad84aea89f525c7bf52d1a5a227d2a1cd439093d2e4626b8b91288f13247bb91468d7b0efc92940a7853611fc3ce86bd1bae2bbc1e083b90be617d46cb83dd03ee2bcc0538a9ea887150c6bc543982ce2032a16caf30bf1504ea0984b0a83b0a6c7598132a6cf4d449b391478a0e451c2875419893a3f1605f8fc4a1a7149c86951c785361b4c199808b06c6471a911cc912396488c3904e959d2a28e2a0bc27d0cde3622635ca0118d626a2a09d23d0a1d50469a789c2a817150c352525b80f6496a9fcc3850e414fd6318902ca7db0ffc28353e58826514a9f1d0b305ad4f8656a93ad8dde3f029d4c2f522294dde94f8508a6cf17545c8445188aa11429b2d35f0e3a144488b5347803a18a26ecc71d04ee376299cc3dd266b0f6c579532585d227ba97fc0fb05a94bde17489e6a5eb067c0d4812ca5db191404552bd8dc61b9c19990c29f2b002c7ca882ca55b298c52c89ff26ea1914952c6d30dc5443e90c92a313d5) (ReplayFast.packedGroup 6 0x239c2ff885310b232c45af87fb18fa21c49448dbd1e5a0fac1f986971e2e14443b291d704fa1c7c7f18183153d12269a38b350cd21c841c2838716d2150423e83e51ba6529a1d4d269268e062442d87050c56124c08985ff09de19143d490d9091227dc46d89231392278436983370dca227c639879f238e2e042f483a9014a075c3cd44898912276c6c6c2dd13852da6918871e89131b4c86c8645166a17fc045889f114232c43cf8255289612242458b6916f6277416e89c496d3227c6398b810c8a17fc82e88990f9a19a439083611b1a19940eb81dd1c751ea69348645268e062442d8b350e0a18ac08985ff0f5227dc5058a31011611a444f88a118e621cca1e86910cd21c6439086c3070a0e1c25891b3247a2da23d4c2c30c8a2cd42ff821f13e627ec23487a919f733ec5bd47a98cd21c6439086c3070a0e1c89792c30802504a10fc64504021b4c045889f114222646398cb104aa1f3482e8b812896363414a81d703ba1e7c244848b0e8e1d0c3d987a903f217e42fa83d90882087c4ad877306ce19926c6c89f18e62e040e988a110e632c46a58645139a27142348c4b07b20fcc13d85f900663632934c85b02261c1451b926924fd4a0616e89eaa4d31c1452d811313a6482450a893711de28049a381890c5608042ff926916f6214c5c68b5f287a4b8c2888509095a12cc2708918a4d30b0c19b82950da617fc33487190e421b0c1b092c3095a12c428880b126be3a6c44f825f0f8632c43cf82b50bf2122424581d715c1216e9a381890e0a216c5368a5f143229d451d83d91106214c76f8b8d14aa50f49e051678262459a42dc1890e0a4d1c2ff8b3510b6296c5088a611466531c526924b9dbe2dea42dd34703122cd438281130e72381442d82332437276484fc2f31345216e42d89d2966b14e49e093030e3d216e39c8e052435062642d822910b64d1c38285ff09de062447b897f14da297c5158a19147617942da872b18c63f4a0c4d24b0226062494089e68313492c42d934702261c142ff92690c8a06244fb89f513e60efc59a909f24a506260c494c1938e525e16e89dea4d328dc51394971ade427e334909ea497216c9a381130e0a17fc277924b220a16d47e1872b24d21c626ecc6871bb149a633494c3070e0e149348687294d49a63349269292e19140c489f72977437c4f95497940228dc90c8a1513a61b4c5bd82951d6549a688b8a26a4974d1ca2386c30e3a3e2c85483871c1544162ff862b292e423e8478a2313fa273c51991fb251211fc36982951f21423ea488b891ade19140c489fb1b1f405c4f941898c8a022c369889f113231cc6f481889adf280436991049713363c4fa485b9712216c6b74b8990b62e226b7c1130e0a4d1c2ff84ef174a423c2da94c10b6a17fc46a4ba58a12141c7bb92689713044c38285ff09de52d484785b52982235647892bf11aa492c5118a1114c228cc23f8d6e91ab4afc4788a3714de23bc4bb8a272432296c50a89d3077e0da414a8cc91bae2e248f788ab0ca210442988ba511a952d628394a99eee133c425802ca11f52d4a4b9403211e23c43ad91fb145a314452b515391ee25fc5368a5f143228eca648fd290b714440898705268e17fc277885b297616d45c894a9298e532495f924b22a62e22a64ca6d0cd629d2a63ca5b0cd62982a54d4c3257e4d8c44c8b2d295234eca62d24b14dd1a2e03d868aa98723dc4bf8a6d14be28ac50c8fd3147552ee9a3851102261c142ff94b5288e136ca5d9260a97f0bcc4eb54bba57e4d8c44f8c73216a487492592ef85ba279a22ad147099e0f8c22a92ee90b74d1ca2f851102261c142ff84ef10b616d494f8b910a7e4e84a5d80e1297e100428186390c7e02bc08088ed03f60a1c13c83611712530647b897f14da297c5158a1914ea28ec3358fd2971323c495f9363113e22646398b2d216a0a543cf921917123aa2a5fd1470a1e0b5416b814903f60e3aa5dc0f7160e138c16b85d7041a04b242dc511218a52d4a5c885b2742212c7bb83e308aa407a85ad0b5139d52e62158666a96b525c478875b14de28b45308a1b21f628f2089c11328be52ce96192e500e600bc01586a522ba30ec7e05377a5861c149bb54a9955629829f1c02f05ad4f0629c84dd09594dde9d092e5a84e0344972523985ca26ba5cccb990be53ec60719018989f32c45bd8a1c88df00b416b411388de044c515945f268e28641008a5f0e0a29b41148a750cd648bc49f88f7140a0a942ff9239172227bc52a829b1f61044e23782290e0a4afc0898a5b14c219ac9a3822914c22e448fd936884534d1ca2386c30e3a1c6411490a904ee382a089d34728be080438292bf11e211bc2ff84ef1722511c26d9239022608cc6278a2d25c30efc50d4113854a29bc477893712ee289c50a908f13d629444ce83bf208a0dc414d948f27de1aa4328870b065a0cec45688b1177a1d8c40a87c718fa3a0c25185bf03ea044c16652398e0a4e8442581051eee0f8c16b850f00f6082c876d23d057911be38293470bfe13bca5485b508de23dc4bf8a6d14be28ac51d92390e561c6433490eca473297c3828a6d12fe23dc2da85ff09de29d433590ed94323f4e23f83bf16f6494c42986490c8e4f02237d4a9268e11bc5118fd31f861cac38c86890d0e2ad44f38b0921cf0b9c4cc4fd39466)) (q (ReplayFast.packedGroup 6 0x27744f0943913cd330606289f48c63184c4da437194aa27ec6ab941d141d01469a380510452315c2a186c3095e1424256816f15620bba114d34700a20dc43918ebd045214f462e902d049e0d5c0b8863084533af4028934706e2207c391871d04ee19a436e85ff09de3c2c31382291af20e240d286310a224aa477f8cc125de525c929930308fe4dda981d30326ef0b744f053038fee0b744ee4cc1946e28545138a5b077e2dec6608c64a55327444e989c7139e27244e289cd1e8311fc3fbc3d908d21fda6bcd34700a21c8c6bc934700a21c8c38e83870c4e207c56a854904ee1a1c6e18e470016411c12592a89e173c2c31546318e46207c37986310a153c2e0288d0306e13af61b88051268e15763918a8088c7041480c4371a68e01441b8855d0e6214f462e86f308c6093c69383570cf305c40bb8f408abb15741b88051268e19e425b8f0b0c4e2e94a23851115aa1b0c26d921d284a42c498193ed25423af44e682e1132d4a864e382e113213c2e2ae8371219d19e62ae837100a24d1c2ff86790402189c7858f1793d20b744e84f0ba1b2385478589fd142229845118a4d1466279c36b93c49e171b74277937704c2503270aca0114de289c36b8f168cf30dc433c937c8abb4d1c02892a1268e385478582c306e201442ae84b71d6a511c3618d790a222b549819425939e504e1798998a6074fb498190b0a7db276450d8a2d14ae268c9aec3bf08d202f40dd8b96a60719ac6ae8ebd13f6283c4e68997017a34ec56c8c7a9d7b00e475e8fb5938a3b06179898e9d7b19ac34683bf194a190c37a8c3b03d62eb44298aef166622bc2519425017a1dd26aec9c705e63b022aec55d260629622aecf0b06e217fc2ae89ff144a29a44e88a4f146a483c509847f077e11a413f82f3115a22c44cd8bf5902a352c5f08c7d093e3ed41fa455d80a21b742ff84ef04c228f450d8ea9145a295c1ec83bf08d2350c78d87f301c62c345fa922084c319ac894925326ba3af413086490c8e0efc2348d5d13ee236c4b189230dae34ec45688ab18e615729aec9c9258e271275ecebd2251494e471896b141e3f4c5184ebd84c20efc6529253146109864f98a0b04c23af2894ca09143a288476f91289e170dc49a380511c2a189c51389d31e164a86398853d1af13c2e5008a6f0dae0a549a382c31e2e12dc1798f0a9e2f28dc9059209233938561b8937d0cf24d1c75a83711722514a37cce15093519e602893470c561cbc33c86f90a7a118c3794679a68e0144315872f06e251ec5c985110cf1347e4ec8a1b137e3aa47cf4b69877e31a233cd2a1018a27dc4fa89f3287227ea1b8c051268e17fc20f8d1f1e2e2da433c934313fe28945348a59149e27a45098a350dae483c1b883bf08d211fc5d488ad116220546a58be118fa127c1fa93211f6b39f42e180b100663ed29a1c2011cb93c5e68f934700a2044c5008a6316d219e49a14d1fa68e014420f81130bfe347c4ff8a63144a29a452c8a4f0dae0da478b8a13146a483c91683bf08d211fc45688b1102a352c5f08c7d093e0fd473e85c3016200cc07181150362049c4cd441f8e6214f462e86f31ef6107c8324e5da6ba0a94540873126ee27f45088a6123fa288c51986d71cb94dde9bb8a3d14363aa45168a5713e20efc1ec84691a863c6c3f98b0d058e48829bbc66b267227dc4f9924b13f54ce633586d71a7622b46398d4b17c232c493c944b225217cc2fa8bb726ee098450589dd26723a5a9bbcd4b18e60efc5858f1f0bd208e40e2829b1f5e1e7a9aec11314024d0e9a18a148cf34d1c028867917494d0e0898a6f0dae289c8878a37103a4ec49058dbd8e622a0268fcdbd16d23c5c9a3805115021cc41e48d1f260727f45088a61258a288c5268a3324d31b5c23f8be49a3f01449a38a8127c21cc42ff92691a3e27dc4fa89f313f64b1e2b890a6a4d3286c7548a2d177a41d69f68f7a9a3f2a049f08731022619ac69d88ad18e632c42fa81eb05ae0b4c0d4838f00fa11ec92a86430cbe347c83a5255920a51c26decf17268e01440898dbd14b53c5e9a38051288e1b0c5404dbda68e01440898a27142a17fc90c8bbd1ef6151c9f64b69a68e014431581138e5e47a456a917e80a33c5c9a38dbd0226299c3828a6313fe17fc52c92550c8a293c93489d1192e2284451887318fa284c23486910cd21c845b4851100a21712934c7051b7a52cc3154f178e0a044c5338a691b7a298c4ff934714b2191492a8f1713a2325c44c8b2d0fd6483c13f52558a7213749e08f2505de10a492a92c69e2f36f49bb945e9dff0b744f44e3b85ce27a26ecca2514ce4dd487d4dbd8e0a044c5338a2513fe298c2ff8a590c8a284c5ccc3bf2716022a59ac2fd1341216e6ec87188f530bc44dc4489a6860fca0c4ceb316f5044e9a381890fd6044a1d4c2f11369044e08983a913ae12242f3c2dd13dd12261d48a190e0a29b49a38189166a29542348a3b140a044c4eb829507b2297c4bf88f70c5608042ff832f09122dec5cc885310b232c45c687c10ff631f4438943d26ba4444348931b0bce475c15a8eff0b89122638283a9268e062442d8b350cd21c841c2838716d242942a0840108fa0f9422c43a98312216c382811324d20ea44e792ef14224d1c59a8a4d14660f644e7862b040217fc2448b7b08d227f4369896f125e) (ReplayFast.packedGroup 6 0x296c4fe8d6f09b62844305946d27124e126b7d1fb2512228c63e8a4d14b626640dd85c508d22842198c21d066228844fd8a4f14a21914a3143318f760144365821d0662136c75a85271ade27fc5318a3514261b4c87d4d6f8a4e524423f8d6f0fee27cc369939e9d6b1eec02886cb09b608745128a27143a18045c48c6fa7124dba198c21d18de149c1988a63255a266c0dd88a318fa17146c7c46914250cc6637821d0662363a58ccebd0d46143c862841d229e40d42b1433198de149c3dd821d0da64af444f8c73102a2c6419890c5229e3ad468c8b809d6b149c50a860518f72c2c61a8c7a9633087463785270da64af444f88150f762c6435d8aed0d46127405882bd0496453c2844b19843a31bc29386d3257a227c63987bb0f3e2c6490c4c6f8f7608744fa8a25144e1b4c19986450dca227c6398b199702074c15c82bd18de48d406685631d791eee58c944709b642c458c821d288e136c3dd8eb523932734847c2f3132d3ad6a1285271d6a227c971947d29793ad663990b505e626746f4898e8f772c644e387bb17992c6610e8b19149a28846ab8a51063228c44e6847f1f222aa258cc21d163227fc5318a59146a1b4c6eccdd914252c6610e8b190da627d44fe8d8fa186363a58cc21d1d6a149c9af889f102a31cc58c86bb211e28044fe89c317020abc24e508f852a42d275aca23144e30167138601211d2f3617989909633149c9af889f0f3e11fca488a32843b2fbc10e87392995218e52a8a4d149e218c52b47bb80a22f6211ac6631445087611a821d0f760cc44e682f3132e3ad43eac2dd13c91eee10e8a4f14ae293452a8d5713f628844b5892b11c628c423f87bb139a0c64664879f1156227c45e88f504fe2a9c4a494590cee161460247bb846a3af410e8a5511c624ac4b58a4d144227ec5278a571aae28c43dd847f046a283c3028bbd0a1205c41ae94b70192490a3ddc47f16da4da4871889f0cea19dc2c288150f3e1dcc24d82a105463fa210ec21d0f761f544e882f313363ad477f47d58f76087402887d513ae0bcc5ec89a08fab1eec10e87d513b20bcc4d18eb528191f563dd821d046a01443ea86cb11e2149c9af889f102a136c41b942523d6243c4a789c3138a0da4a0047d591e227d446b895f123e288c4e3829506d214240988bcd23921f3c3ea864f0ca222ac45293a504fd1eee3dd937516311eee10e87bb140a28ac53a8a3b2422275c9bbc47f260709fc66488aa8f77087427787bb11e2281c5168ea913b20a54880c5271ddb3e4460947bb977e149c3dd4bbf91e227d45118a1d26060ccc2b8852d0a563bb210ec235043a299c5349375267e51244788899165a2ea41988a34843b08d4198821c8d532efc585433180a21b2c26d8ebc843b13bc3548a0511ee24fc4bf8a2b14be29d451d9211258248bc23f827f115a22ac458881517c21e7c3e78c7d1c023aec25e829b05420a8c74980e307b60f744f782d505ae1d243a382730f321d9c1c78ecf0662060c18a821d0ee51aa627788f10d524d0498491fb0a4e14b42958a2d0ae20ccc776d0e50ca2235c4af87630f2628b4984857104fe22ac3e788ad17c20da4984940326220f6435d8eed09853af628486a381ba0af415d889503c61a8a354d3030f7623ec4a18983140e298451e8ea914364ddc199860507b21aa46bcc361289d1eee4788ebd278a1aec9a7445588fe1e7456483bf0c0a2dec8f785e90cd2440206ec0ab02de037211ad0c5229e14442778455046a2954495896b144227ec52b8d57279a4424199836926d2110c44f88990cee20543e687bb15da0c623ddc3130f3e064423f858688ab01442888b1908aa2f6485844558d9643148a784db13361eec71d423580a21b2c6bc90c5229e144426d823513ea28144fe89f3202e190c22a91eb1385115615d92fd27e2115211acd7909b614442778235284a47aca5980c5138a27644eb88c7121e253c100860527de438a11acd7909b643148a782350f764f8c53a88fb1286260c5308d6d14365006199906ea1cf439c4f353e3a18a453c6bc84db0f765184862914f1af20da491782350a220ccc5b6889f113220543e68aed062604c42878f77099e4bf415d506f8c0a1aa2576c6bb10972bb415d47bb857605f406e884b020a22d41f182d704e601ec1c742359af2136c288868d1456257c48f8a23145a2644504833316da438c1b4936920de06ec302889f114a110c2bb8677040231cc3ac876f07461eec1428235046217aa785cf7d097935e66bc80510d9535e62738f0b0a224c0c6bc93c5052a4f8c4e489cf13b250e44e253e3a18a453c15d812301924f8a9a7d40128b61814a345303a60627d28f5d34f29663954478935f113e205441b82f3120e263c4a38605134647ac87153c5a6065074981922f299a297c96293c4a99b4c0ca6694d194764844a67cac3143153361b493c4a997014436354c385e62762a59c99105e6271a9bbca7513e23aa44789376a8c327bca2fc2e713414f1e17389929af34c0c58c8d7905364f1ca0eca7514c23aa450d88f127db0efc37c53c796324c0c6bc829b245e0da49e393c5a802516c1df86050df20ccc23f88db12c6248c3545303945628b49818a1c963327fc5338b1914d1333687f8ccca6ef2db414d8f90a60715c487152a985fa2642785ca071d7b51844fe4d7993e2)))) (q (q (q (ReplayFast.packedGroup 6 0x448637f922e809b093c0264fbd8eca1d8c54f8d5d0e7d3c2e14a85270da63e4468a4e5d8dae340c5394e15836a16e47854df38ae636a60da85be9abb19bc0f985f49a8719b454f4c4186da19dc3864bf59be6311a598ca2914722754539933d26ed1e4614283a28cf30bd44e6441f9f224d7a10ec72105aa1a143419354840b294c0dbc301132d048e17a8988815b0874a01841f024619e4540944709b62cc45d2851115aa1bbc5fa8791015a27d44c689f3040a27f2056c21d1882500c20f867902462a04a238b31174a2b543778bf50f22144405684db27b606dc6a147919f824dca0dbcba50a22511c26d81b7142629644cd8205877e11a40dd8790836f01443358d3b115a22c46588c7d036e518c4cc41b78cd634ec4588c7d115e21cc4568cb11a9631cc115805109de18045db945b1106512c79c83bf08d22c2c65a83d707ea1a5c2bb8205036d350e5128a2113224f6433581bb0b8a319e5cf8d3a97eb0874a01841f024619e4598944709b63ad2598ca8127124f84a5a40ad843a19e4a01841f0246511c26d8c41145a295c5378a6114360efc23489a303762cc4283850910ea02b49f84b319502144437787919b522e5a33cc21d2806107c091944709b6509433c921d0f2227fc4fa89fb131a270c4f9866b08d206ec05e83bf194a2e5c32185110a0e142437d923f27e11e4610e9403083e048ca2384db21622fd41619403043a107c091944709b619e490e9425096e35747da91c9008f0da43358ca50c9211a430086d70e122cc402388af1162243c4a7898910e631f40dd86970b8a170c4c2827d1d124482023c66b194a191c32483bf0c021b5c3848b31115a22ac6398d4b16163d643c8804697eb500c10e841f1882048ca2384db0cf24874a1284b7174a03142888ad5040208ac85890d90dae19ac3008d3b115a22bc639881519621e7c4398bb7175a512c79c8bf51f6a0efc58585e9038a191c61c8fae97eb4a846ae467998820874a01841f0246511c26d921a883f1cc429e841f18ba1bcc69386791561048e62094031a86385409189ff144a293c51a933f241e284c52c86d71f7a11a423f922d0c2e0efc4568bf51161048ea01821d1882350c70a84ef00a21b746338a81258e3ef472e812320ea2d0a72ece15258e19ac1528d3b115a352c65893210c16313c9a18e5d270a0efc65b8f1ea643277450882e5216e4ce27ded403043a31046a18e1509de014436e8c670d7e3ef499052c793ea27ec4fb89f3258e27f270aca0114c61b5ca5e4c679732044470a941d04c227fc4758933144a293c4e8933f241e284c52c86d708fe0bc49168469077e185c45688151a962f843f4849f07ea3c4c6334261a83a19ac1308a2323fa273c23f8de513f9098685b82609c2b38544e953218dae4f6c08c922d144a28d490789e9115a11fc5f093209f7b0874540938927c2142428380dd07fe3dec15d4119a7b6198ca36866b1a7622cc3ac88b118fa22b4457943916022f8423f8eb7196219ac36b85711cfa414c2948ce7097a04641ee83db266a06ec17383a101ca279c300879f05423df43a3827d04aa1d9c11d83a29a873104a018a3d145a29a447d89431306295c5378a610c021fdc50d85290a4a0f6485383bf1a8615bc2b987f50fe62e345868b0b0bd248847de8b7aa97b29445009219146e2854a5dc36917c93a461b48d3b1d220c32a3ed32113d151b69e389e0a8d3268c17389f082471bbc9f086cb0576048c80c5463837617142348a1128b72eb40f58039279e078c10a54399a7622c463e88ad19622f84a1c8b0196022792a1cc47f0ae239f48178ce70b7e12f408c846103764cd64cd898b1332180499a85f4a83b28d460182611465385650082951c291fde5168a6f14c228f45348a571d521fdc50d540d933a0bdc4dc5403843a014461b444b8a8e152456a8b8b0dea091c35a844b08ed310610e805118814fbe3c9813c9b3b367450e501b8e321c749fe901aa7c74f8c309860b13714f8e50a860d13554f361f18b249887122c6214c4f8cd6182c62753c585e6270a9d2c2dd13154e7e84a89c8a1770b7485d52db8c861a428a9c9fb268227dc50393630ae2227c5f0918e9d7b34b414091d69adf0b744e44b9989ce1b2a0e0c7390d8d06060c0819f03812c3e1b1898a96030b9c4cb466393be0b9c4c8421d843a198c58088d521d60f3c26b8a5f14ce28140288b0f14ea29b4a6492db11052c063318a2b1476299c52f821d0b6a01442778b0116322e46536860122a5115623f84549603198c5338a5f145625fc47b821d0b6a13bc39587190cd228643028fd317de29b246ac4d7099643ac3958b008cc7198c5c8821c8d7b0b744ec46639ade087433188d514b2296c4fe8a330da611fc508860b07b2532c39586bd14c123563318d6f043a23544ff90c3257e27dc39587190cd252ea46ac6631ade23545318a130c8a185c5cc48d59ade08742da8051216e532c39588d50d9617542718ebca5c7138c365524389c61b3288bc72b0d893d363228eb5933a0b9c4f546639ade08745128a23144e198c3008a2d0e561c6433491169d6727444db82f71335115675984549adf08740288b198e6a1b1a198c11f1e9a0c4a10ec33114be28ac10e80510d9617944d08b19297d1eee0e98b0a8bcb299c536860109b61792198c7bb043a0144365833114b2) (ReplayFast.packedGroup 6 0x16345018a29147211fc2b2930314e51a9e0088a2914a628e4501822914ca0a94598847f1e1629c43538a6b0aca2974387d0a7142d1a9e67285e38d0a1c943534479a7622862198cb152761004611480110b1a15941988a25146a27fc9bb8a68866308a4008858d0b16163c2b2833113ee485c8978a0713ea13bc23c853d0e621bcc4f993b110422bbc32c8a010cd6395223cc25312ae233c48b8a05224227cc1ec93b1233a324c40e8be1052e0a6459988ad07761c2c1b7874f153e20143a183fb07661dea198c229002216342c5856506621cc429e86f30dee093c1528d2706ae05dc6f2870f08f2178c271909519861b5c84f470f943a28b451386d706d219ac38788ad1962282472ac60b16f53796398900c918b11fc4624331845200442c685650661330e14a847f192a0f649048de514350cc614a85b509de0cc46618963147a236c4918a3b0dae438c1b4832f0a5e14c413f88ad11561f0c3cf8b5f0f9e12142418497023e0c4415a8767038e1d1a661c47f052a4e5436988c58f6e1f943dc88ab276209fc50d46b385161aca198c29512be235c5168a2b065e1b5c871836921ca09fc20b88ab16be1f3c19848659cb2295a3eaca5f14c247ec9a78a4c802308a40088a35144a11fc4ff85650faa4c0c53447d5946a168c2d08a25149e27fc23f8f0b14ce1c8c7ad8f8b1dfd115643289a2888728c451b93091cba0d2a130c7290d0a1c6a008c229054a115466180110886281c50084ef04c1110e50285a10b461c8c89782dd1f16276a008c2291986110c22a8565054a13bc00887d5146e507451e47d588fe4c0c52b8a6f1436429c53040118452330c22184550aca16842d18e55002228ec39191b305ba3e2c4f0401188fe0a943ea91050e461b1c2ff88c5276e0f6469486690e360e1455d93b117c220f44108b3f10e60f648538469193a25bc28885250de60fcc2e186430022312a9dbcf8b2503002c43348c594b628541df93b11586231440e510594be44142f286ca8fab4a043ea82dd13ce429c4ee4e558452115472a8723262d425e7c590549d8b0b7484b44438aca289c2218a2d04fe22b4627cc4f1411110e22a8a2b0e46168c2d08443292d330e11484550aca330c4fb8a0513ea1cbc4fe918f13e620741df8605158623165c688c4998708a476284550aca0a9466180c50c4e30dc9caca3b26ee29d2661c22908aa1ca42d185a11d8a15941528cc31b3e39142b284551d8a16842d1872919860ea43948b930a222b0c17889aa998728ec8528a5f14321a141df860527621c6c40e826b04e22e3466188608d4f1a9c811531789ce1b228bec5111725454e12386b09d8b11547628a2aa0df367c0624ec59c32367e3978c6c980b31f46cf445588aa30144fb86dd268215949e98a0099a32b7c7624c0588aa1b742b28c0519a228dc9849317146239764518c7d22f9334636982950dba11fc3f087e5113220749d8929a980b11541528a270dba301451147ad8b86337c04544558dba0a9422a91530b42168c394912f0d0a1c6c1c2939488ab159414a86d308aa1eb4600847f0f3e3c2c456827f14ad300636e930921c628f23d6c6d3052a15942778a2d12be287451088d721c609fc87283690a22105c29688ad11561e7c5af87cf0916487c08f81310ec614343c9844f027a060c2d844558b42168c22a87290cfa1c6c1b083330f5a11fc4b188db124628c4519906f14151eb636982950fc23c2c44c8abb154e0bc4135864313661ace31386ac88ab1ca433e871b08860e2413584550d2b189c9b744558d5a300435944439f164142114c0ad14ba4edc66886dd015a280c2da8a39145229944bd88f3045213bc2218a6b08aa29cc7e486691fa6285a22aca6b14060cbc15282f10f59110e14a87331cba115450b4435888610d434a4ecf8f323b3a668c0ad1452280c53886d3052a28e423f87e1113233445548a5c86cf0d9c1864cd1815a280c19786d3145228e423f82950fc222643728b6d082e25243cf88ad276e29945358a5d0da624ec4bd88f30ca21d946688a731a7609fc33b858519262a7aa0bc0bf0a5212726f2c66b1bc9500e70093f10eca3a2405f849ca7e319240ee85eaa76f02b45298a39145211fc5018f0b015a299451c82a5142e0f645298a2908fe29c49db8a6b0c1629741df90b90fea2e3459993db96160ac424f53b7815a280c6818b30a0d312048344c4980263122446c607111941ce7969072a45b1bfc91650878daa421a7a1c7311e8549462cf9250a3af02148eb53558c0a2dea8c8c4812321438639991e91abe45fa834c01320d138560428e149893339c6244ebd8daa4382008c0111d793f4e30b8fd2a6731b3ca4f488da0ba2232727c0891c9d2af63698abca0e71b4c83946558b3a195231bc63700b9440e0a691029ccf11fc733533580ae52c274dc2951d3542162c190849e8713747a14c9387ba324a67fc6d719fd221682e88849d231b5c748444b8a7a112a963c601282d095630082549f5f00547d751d78022475a848c5a5212130a63018c28a0af14a482b4ab584ee2ad20f7c60703dd366602d8d9896ab1b545aa51ed8c2a47b28c8c6d12321444630b9110a1af144c86b51498b3a45227c3c3071f0d2f4e26f8bd28173015c05c523fa76e2b6a90fc6d3243d48be18393da91ab162446a4fc98b1a3f22907c5430959)) (q (ReplayFast.packedGroup 6 0x144456d887a97ab24945c486cf189e2f5446d896312464c2455fca35146228cc609889f18e6205450583bf0c0a405c62285ed0ca22afa5eacc4f124a2e243678bd51aab47f468fd1fb1826227c683cbe124dd2f5623f86cf0d1a1afc08c8bd519cf293c9ba8c13113e226440a87e9165a023c3a2cfab15be2ea41df836d0e892f563678c8d17aa330e23f8c13113e20545628a0e991b15c4293847f0d9e304c44f8899114620545f087e9165a31f441b8adf188216f4637ce150b7d313e4928b890d9e1afc08c8a1d1442313c4558b5f17aa304a627c6cf17520d84600d3f710fd2f562888adb296d2e265348a2d147a295c53085271712286c1ec83bf0c0a2b1c9bc8d1f1022205c0e98627161a2cfc91083f103d600cc10a4b89945a295c2938c13113e20549709206924b1afc08c8f0f0e524ff45f785650b4642940058f5b20a246cc41694b715864a0247cc6cf1da22a9a3a2c5710a4e11fc7dd889f114620545f08c7d1c023eac5bb8eb719ce1d14a4a48e9a14a002c7ad90511c8e42cc55d91b30d9e0b6c41687d7101e43fc5ea47f9a14a002c7ad9051157646cc82f882d0fae203c66646b3868e28ca353ce1f13dd08d611a8a2c86e30dc44e180ad0b1a27d42b28dbd13fe27f45038957119e27dc48b8a05224227cc9d88ac30c0a20745f0852f1a422d7c456945908874ce4385437188861a9c1b88dbd14cd0dc65128a59015a163453486d7146a11fc2c7858b1eb6159487286430c8a298c39a86810d664e241b846a7888636f4056858d0b16163c2b286a7147a28ec51991b321ca0d1c32187350d021acc9c4937a8d4f02b42c686a70e1f1b4c36b8a748d4f1a9c23f80ad0b1a162c2c785650e1e1fe4474827f115a2f84476877b04e63bec16b48e9815a1634462ca75298a29823fcc8c50ff208a44f7823313cd1fe653a8a6113e20ccc322829b1f221b92387c6a7015a16342b287350e1e31b49c4470fa45e1c3c23f870b045222b45f093b113b91c3e39a89f128d2490c31382e5137d1a9e6de80ad0b1e162c828858d145a1594515823521ca1cd434086430d6631ba221c9c9015a16344ec89c713a2159474e88ad138a2f849d842298dae0a6c70841198232280c1148a3914e62994514847f0dae0da46aa42698432085413481fe8453046411489d51452110c538892514a628e452e870f0aca29ac23f8a650d4e02c450b83d9077e1fe485c470f823228a452e8a39045227542218a71124a29ac529870f14c91c0637791d88d4f2a0415d86ef20ea0aea221c229023228a45018a3908fe294c532893b12f623cc3698b310a4e2db42b78573113e205474a8fab18c20a8c1508a5d0a4e2db44518c7d113e205444c83330da638041df83b90b8e1d0c3be8807153e4b1c23685c5037606e4060437193fe27a471c92f084c31c8c8404119815a15941148119149e289451a89ff08fe09844818a69197a1b5c13f88ad11562f8473e80e305aa4a8c4f44261944a293c4ff80ad0aca28d44e88b310aba299a08cc2290232270c13080ad0aca27ec50089f713ea27f485389f284c327dc4fa80ad02264d042b289f3158627f208cc0ad0aca08a435382610886240c65e811906e228f451b82d304fe19ac0f588ad196217d43058a0a86e3098422180ad120632f41b882d305aa07ac071847f0aca12fc4108be115de22b413f8a1b0c1648821b8ca5114de0b5436b83691752038c47488ac823308a4353826108860dc408c89c9146e278417289af18064d0a08ccb89045202b4353826108861c042b288c50232225406488f8971308a405686a704c2110c38083710aca23149a1860b2642286a08cc11928d1231653786d7280e443c455470188fe15944ec90d90dae383c74e437188860dc4056444384c202b422185650e461c0454089c88e031c0454089cc8e032a044e989c5214e273a221c0ad0b46168413085650e02110c4eb8b892149110e056856504c216842d18701088602b42d185a10aca23145988b8915752bb65998b5f0fca32345764b318a4e11fc3698b6d113e228c40a8be10f3e31f45bb8fab18c23adc78482a305423a4c2df873f03761df406048c588fe1b4c463894f139a3b6c199852704a61b9c20f889f11460a8c1508be118fa12f46f98f7c8e031c0451d8a5512fe24fc8528a6d13de11fc12982e525ae28644108be107b211a43058b3f107a34a41f985c305ce19b401b81b51b011c0638084428fab337c65a47018da611fc380829b13ca27ac8bc8c9d13b91c063f08c9511320f6494d4261815a0984380811320dd1c064818cbd0aca0dc416a80e30e0228ec52a8a7525823aec36b8d068e030b5407186d3180211fc25f881d16be4a6c1ec944f0c0a1f521b8c565245e0dc451d8a5514ea49a450c43718da63004462829b13e245e48714261815a16842d1872906e2044c76d870104c10dc639480ad0b4616846368b3106e21ca4636938496632cc45dfd0b31c8e0b5a598c38504c10dc6394928306e21b4c33e871b071209ac13888610c86405c8698a0a8d4f02b42b28229138e1a9c516827f115a2cc40898c4f144d2cc65158a2d144213bc5df46a78d4e157451546a7815a168c2d090510d4e288c05685a30b4241445988b89870a1dea598ca270c0228745c4936e8ef742b49c446a78e520984636838526dd08a600882290d4e) (ReplayFast.packedGroup 6 0x1dea103cbdf1ce6002c9ff8401040e0ae415e804d25fa190418d82d4840f2f7c005814d0802143c2248e730c4e323408b82bb0c6a4bf4357820705ad32365ef800b029a1004287844927fe39cc31382b7009a02bc8f386af0636081c1694bdf86fa3bda474c68d00ee21d403a807311d1211e23f8bde8ff3288451689df14561b3c6778bea8fef11fc6308811102a2cb45ee889f0fee115436786e681eb032407a80ae8fef37944f7475b8d1a01dc43a807500e61fe22f2c6bf02320ac42f28bd50aba33346468c01189e002c55d8f9520a23d6c80b88668bcb1afc08c82b10c6e1ce411a88630d92139c2f285270fee1d6c36790a314b118de1a686371d564624017807500e600b4423463795aa2f1c32f8636846b08d451245e58bca297a57ec3ff20ed199e33394b915f93a260648125015d11be017846e9cbb3db443a4e598c1640021e2c2970789204e72390b31026417a181cb3f06061dca59acb35137938e62348e388897112c8314e3992021a5a6f2ca75242244ea6dec3db0be5360663e902e9a0f07ac6984c238b4625761c1871c924b0a4c3cf475f8a5a14ac48045e79e1e1ca49fe8b8920a2168c38e42b18bce3604158894f121e231c4e889c9138e27344e789d313b2180423f8eb10ae234a43af883d1d2624923afc3db07ba231c4a78be1196239f45d680e303d62bcc16b89c08563179c6c082b10d7e04643af8a6114b247f4a6383a91a0e22b489d870d13ce0d848c491f905aa0b4c56a83ff105a4cec6f247a981d61d1a3afcdbd0bce36043d488db12c6248c51a8a31147a28dc300866b12ba11a465286470c922dbc6398c230ebd2dbe41e88710d2e09f41cd85770aea2a7ca188900873722b4438883d0736170a3afc3bf08d2180463988151a962c2c1fa81d718723a243af82f3006d257650587a99b7a36043d4895d16de41fa70fc1b50b852dbe5278a690ae2415c49988eb0402284c234861716de20f443888ad20a6170c0da839b0ce619c473a8e1585021924625439b8e1a0e6c34b4b6f877e11fc63988151a962f845b7849f07ea3c4c05b80370eba1cfc0eb8b0a92bb1ea46de8d810562257452b86dd0c0213bc33592529c2350bc3b2495d9b7a11fc3d4860119ce3604708883d12ba15c43359057214e4c3c469892492bb11fc3008ce711f6260c50d90a71bb215bc2b987f50fe62e345998b0d280648844ae93549c23180423f8c731a962f846588bb724f22c5c6ec8a1b1cfa220c5d680e307b607ac57982d713b937661ec90b88f53179c3d485e71b0236f4528920b20ae298c4bb88ef08fe08046ec883d241242dc50a84bd077e3a0440e8821171a2ccc59f85e916162dbc1f882391e3937960fd93fe9bb311fc5f08c17142936f62f38d81144a288c5168a270c0219ac8944d8185621afc08c8d558e46347e775891499db09f43494ce7805200940138f7e922b3a9c37942b18bce1afc08c82b113a2273c4eb89d3046627645ea8c01189e3b6a158c5e70562218c48a8a3b14ce28ac47b893f12fe532452f8a6d14ea484423f860120ae34a449283dd07b62f846588ebb175a038c57981eb05ae1a9a158c5e70d7e04641588ccd98022f5462790a48563179c35f8119056232366008c4f294e2f5603a814d1fe92b761c08383294d0ac62f38add0d7e04641588a35149e4dd4531833f0c8a1ba444f88151f560efc50942b197aa1914158889f154e355c2938fa6989f168c81c42b18c8a31cc6638b81102a0ac4518892d125625ac23f879f1f8a0a641ca853118c10ac6a488527102a31cc23f82b109392f5651b8a5126e20cfc5ea889f0dd230046278c8d1f2a330e1138bc500e932362d193f70019313e1c083831f292f5640a8fab077e285256ec6bf0232288c513833f18022b7444f8fe10a2248fc43f4add8d7e04645128add0d6e2f845ea4c018b42062c2008687155a143c86294b917db0c843204bd58d7e04645c48c010aca4c425c4c38120d52b763008a1d1552227c65882dd13be34c40f58f3f0bf1249623f86011a520f7441e8871115a414c62090310ede3cac3b1491590c6249436789150a4e2b7452c91fd298e33b47dd4add8d9e2b7451a8dd914c52b766468346924b218c5348a2d1286260c7548a6114de149c19f86450c021ba444f8c73102a4ad4a0c8b8085630ac45c0474585263e422f3c6bf0232179c08dc72f0236418a2f3c68d0d7e046449285e70e8a253c46389d11392271c4e689cf13ae276487f86cf17520d8420080771eda053455fcddd06491d162f389250e8a297c5158a6700fa01ec35f811917aa53423a2c92517121b3c3a288db12c6248c9848abf14391d164928b890d9e179c56e8d550d9e10bc03e807b0d1a1afc08c874519862f5628893ff00ed1d1623f86cf0a4e304c44f8899102a1fa4596874495bb24945c486cf0bce1afc08c8a21080201dc7b6814d0a223774609832511320d845f645e7924a1a345ea85b1035606b416a85e71382253c46389d11392271c4e689cf13ae33344ec45e7924a2f542d881ab035a0b542b285e717121b3c56e9309182622645968be705aa278256ec6cf0d1a313c68f847f0d9e339c6468adc989f0b54a4b4bd5924a1a3435f811917aa253c46389d11392271c4e689cf13ae276487f86cf17520d849fb885c97ab249435f811917aa299c5158a5f29a2))) (q (q (ReplayFast.packedGroup 6 0x11e01780d3068e034c05a802f015a15943fc83ad007208d443187390402502445688ab18e620546588b5f2536226c02386c70cae1aa69568a668caf17fc1df8b0b03a60ae415e923502f602c402e84a318763bf49b84047913648748588617008d0eb639c8cd6868f281c4628a6881a71fe40698b01005e02b42b287f901a62aac01c892104020d1c54086c327c209a40e983ad14d228b453789a31436298485b81bb08d22c2c9f485c2875b226c48683ad1402298c50a8ddf216e1aa21d6c2a50cae0eb4978877514250eb685b8ad9108a2cb46ef83ac95b317ac2f686430762495232bc99b216e195a44dca59298e296c44d89989557034c3fc8b01005e034c056892104021fe405a8565068e1b2ca348aab121b289c4c889df27b227d40dd8dd112192aae55592f114c6284c3ba899a95573ad42ff82a50cae19ac44d85ff03760eb436b8ddf06d234e445883cf18fa13342df8f630a2214343198ad8913728445558775837611a46e846578cd626343ba8907131626644c78b0f11350d1e90d83472542277a1a3d425243a42c485b8047875a011c7da40d3805e02b449087f90aca02d426d8bd901a61b2207cc2dd138d034e2ff81110dba080425b84ef068e0a9432b8a2d14ae29bc50d8a6101a620f46a590b9079e133407c887481a711a465a85c30a2206c456c8ab10dda034c93b4ad985de495232bc5ff0cae27ec5278a211256293452889e5141e377c1b48bdb077e22b411481f518e617b42f486491f5d226e1df8469228233fc45681f50c9208a46398faf0bd9195e2ff8657144a29649788a63142622b445788b1077e11a46a5887318fa170c1fa8e811c2a475a32bc65725a2288c51389f50dae34e41e784cd01f221fa32bc5ff0cae280452d897711de28546ef83bf115a22c46398c7d161617a47408e931135195e2ff866b075a1b5c6ef8369115e22c44398c7d0cae34e41e7879ba2ee133232bcf3911ce279c50884691d023a4c67f931b0cad0eb633589f313fa276c1df846922760e6c65288b11a96191c3248c7d15ba0fd21a3d40f15d20d1c51288d7123e4b445118a2713be271c4fa8bdb0cd61b5c98181f51d2234e41d680a50f350d1e78b927f0cd62b646ef88ad115e22c46a5887318fa3ce41a389c5139e0efc2348e8107ea4c6c56ed1d70b850d1e16e866b13ce244c465834713b92b6633588cf122e255c4f989c3068e27f24b2c2d717360b52474ce47235d1fe601780b50ff24e243158bd928a5217e17e898c8ff302d401780ad0b3e166c3fc8819898e217c16b47f9816a00bc056925103f61fde96982d68f7f03fc1f184cc8f230dec856466785ca2692082c14d08f604141bd80af064a05ec070402f816a00bc31b93a12946053457e8b6b0b3e1d6c0058ff7044e045c83b834907fe199c320475b86f60df4476402f805e1b7439c80b50aba4e840a68b6b0d92136c3ad859f098e002c057822723ee03823adc0b5174a37746b342cd8dba1b3c677940884db09b410b402f816a0b340178e3e88f703fc80c402f9a3e00bc0a685e716d60ca4a508d66805f00bc4148077005a01d403982d725b90b3605a82cd24c211ec68f45e78dde45d41ff8f6c88f702d401c83c90aba179c0a68b6b08f61d6c08b8d67064a07a403f859f23e6084a3adc6ef22ea1bb448245e7925200bc03a86c3235d157623788b5029a04141be8b6b06f32e6c16b4347877e11a465286470c922dbc63988151a962c2c1fa81d7006e259461c42cd89b624a407c814d099a2dac1f142b19d8a42f2103c6051779074656c8c60816b1afc08c82b1016a07441038bd50aba300462791b2840f3c3c39493fd184646ca0e8c0b5147a28d415886bf023218dc9848a3b14660d1c10389e1247227841b58a3514661b3c50e8a311246258c46d8307040207445bf8c9f113e22642bb85750f8e2cb438486770ee61e2c110836b0d7612148b180f3859a0b9c0794221902a1e7c24d829f053a3fa20e8c2330d9e193c328806b115a22ac40a8b5f20261b9c4a4832d0ece1d8c15d82b90f5e02c40e981d109421e7c1dc905883a31e2c3e3836b0d76120c3a381f5059a0744173822100ca03ca035c36b0d9e1c245c1837917ce19dca2b8a9f00d622943b287bf0eb206e41a18790840f081c9c445e58e5231b222ac29f0e8d03d615b8328816b1afc08c82b10bca044c05a8bd50bce1ca45f7867d27fa1c6c2b285a315ba002c8528f5b296e2b0c43340b58562179408986bf02321fdc9c4875b15fa240c2f286bf02320ac408987f727121d6c34680b515fa15940a6839127fe0c94288832d0ff223a444a80b1272631843678818816b2bf42b2814d030603d46e481ad016a0cb483b8505016210147b685110ff2115423f884718c20f644088bdd28f92bf60a68d6715fa143a3fbc2b10bca044c35f8119276a081c3ad814d0fee240c113850f07fe446a3fbc6bf02320ac42f28113040e1d6c0a686270d961fdc1c893ff27ee0c942888565065a1fe464682691d1200e2646c2b7015e038c23f8e97103a23a457686cf14d22f7e5308ac3143523a653394cf14bd1fde35f81190562179408982070eb6053431386cb01ea139a22ac47f0fee211c630802908822044599881517ba20ec44f8455261e51f433b876f100e11b4817892d0dce2952103c1130d7e0464474820706f6) (ReplayFast.packedGroup 6 0x1a7c7fd819f02da3e8c83b80731d564a7a070c02f059a1744038938920ce00841b880e108ea06f41c89482837b41dc0a591e30652089494f40e18e6a0382085c24d20f103860b6883520ee520c3588391051e3aac0394071805e0b3483385d100420dc439a810b037a1a7c038839100f6067c7d185e10a7e138c070910300e501c601782cd20ce174401081bd0e6a2c1c10b867f00e106f6085802f059a419c2e8802106e206f41c8814b033e140c7d18443253e091c11f83288a071744166802f20ce00841b881bd02160e4439a91e308e7174c36444438bb200ba0dec02f20ce1cd4583821700e211cc41a86b1051e091c02b823f037a0ca47d1850307ca4ada085c02f059a419c2e880210e6a4fdc2218ffb0f362c1c0854443805e0b3483385d100420dc42ff8443241a20642ef9213005e1b3c421845b08e6529c8d9928120a23d6c82f8edb077e0a4c8f74843805e00842ecc735106a1ac223cc47909c6176241ad3351b8920662e882cd005e419c0108ffa888700bc83393f70e6a2c1c10b810b821607f416d40218aca162c2c7800b214a51e4a5391b3250241447ad91b90d9e37ac30387d70042203c56193b11a4214bc40e8be116be22b4221479b8cfe10921b8c371059901c682a807128f11d6e3678bc88bbf0a3c11f82470645174601782cd0b9f1cd4636450193e2276417089a288f3177ca158508884b417c172947886e32c6401742cd805e1afc166801180220dc21bcc9fd13fe281c500823314090b3601783790b1e162c2b285b509de11e428885010a7a4a7c4768235084a210c2e782cd065a01aa2e7c75b1ee111e61bc8565103200bc3cd84ef0b6a08d42128843106a1acc23f83ad281222b45f08c750aba138c2c783c90d92173c2e886cb1a3a18ac10882b920f20cb4482864308f1210e5348a3d1d52286c5378a61182e42246f44835875a08d4a0486b30d9e22b423f8c73124a42d240cc02f06f2162c3cd875b0a0a323a3cdc7311a3d11e6a0488ad11562f845af8dab147628ac23c8a66823b04744f046b38d6628d22aec99b133a08cc4cc4379805e02d42ae83ad09de16d411a842527422b6c2888d6715fa0de237ec6452089157601780b508974e840a693f70a1e10043ad4379865a0de2212ca671722297a1bcc379113e31cc16e90b4875b27c435389e886f31b9c36791351fc2298210bc37d1ff502d6398853d18ba24541a89175084a2bec2ef85d9271a138c0de402f816a00bc2ce82170e52406a10bc0b5005e16740568d55180202d4017859d015a35546278bd51c15046e537864514c1044e4e889d913ae43d44e740f591ce24bc4b78770817303fc1bc8e6a808f0a2c0fd8216805f011c0568565005e02d405c811301ea046c01d83ad279e112c26d855c8cab38d4533455da24224444588c7d11562d7c456881525064dcc9b78527251249641df81b123be128a225c663224224444588c7d11562d7c94193730a4e1bf40dd9258823703d401780b9022602d402380ad0b3e166c2b286270566046c1d6ca071ada29a45168a5711f6250c4c18a1b14ea5004530411b8cc600e4890891111562d7c94d88ad18e609a40e981051c6a046c5bf89e4823724444588c7d11562d7c56e410594ce2c3c52f40f5817202d40178047015a166c2cf811b271102e605a8047015a159401780f50172041486782b38c4e2f62082d21b24c244848e4891111562d7c9b18527296502e605a8047015a167c2cd802f0e5e30dc5c9862715aa13fc05c92a681eb02d402380ad0b3e166c01781050566011c91380b501ea42c4a12947321ee330429391ea8567167c2cd811b8c4e206436541058e5e2e4c56a84ff01720e3c96440f589b62b3a035c2b30651011e03580b5008e034c470406b816a011c03584db1556225406493aa81a7118c237406b808e00bc035811b11c202d406980f505e6167c2cd8edb020a217207ac59f0b364154082884281a702d4a5a8ddd1ace3e94069406b816a01ac2cd84db07c61e6a035c0b509b645dc2654047805e189c05a804700d61b2c5ec855d1556131c01c88750caa09a40a682b7015d01ae0178627008e02d45ec921a808f00bc313844b016a0eb402386cb17b200e413481d300d62aac2b2859b0b3e131c41a88c510fe03d48284835906a03d47ad48c58d9e2dfc46240f5829a02bc11380f496ff1b3c5f388ad115622c46398b5f18fa2b745268a0f161f18145854add8a4e2dfc2de85bf0c86116c0dd919f20a92aae57e890d80ee01d40398e0a918b279c4ee887d0c0a528c57e8b0b06c215945e0406b90f6528c0a68afd16d6167c5cd90a50516085a023c3ad005e189c05a8bd92162189c05a8bd90cc602d43138bd908964724100868d118a1594930852700d622ac4588b5f18fa011a462d1c90d1a02d45d285111bba498403588ab16be3eec069cd6710b901aea1287f901a61814822948f0ca20bcc4a7890f118e01ac4e047f9a74a2622225c72f08950eb62ae80b481a70bcc4e240478b7e06ec4c48fbb134100be02383ad27a2011c3fc9373075a00bc056856501a622b445788b118e6352c4398c7d270e1dd43358657290a0da49c28bdb279e226e3008d7b08d239641df8b0b26360fd42e1820323ad1dd64db82fd1335195e9688a2327ae2f6a1d6c047016a0d1e3158bd881a74bcc6ef92490e19)) (q (ReplayFast.packedGroup 6 0x2ac40b8817b0a1a3c947ec41638a861b742c6892102f216742d185a10aca124c37f84ef0e2a1c441688ca9076229ec79281631f9e1b044448b8d086e28449d38ad8886f1b044478b3f24f2224463e8889171a10dc46d8923146246cc51b8a33196a094c2348cc715b24f941f585c304720f5c61744378d82223c59f92790eaa35dc05080e305aa21d20b1c93312e6284c51a8a4f14c63d6c12984690c422e54360888f112221cc59f8c7d07d6058c2e183d5036a1d3c419886b0a6e19ec76542d18aca167438a83cd24ce29f48b6860f0d82223c577908281df0b442fc40a18c1e1b044438bdd111e2bbc59f83d91aee3c4c60b83eb15660284077843724d921d678f89ea8e231c4438a854323f2141432f86411e661432433c6090c1e285242ec28d03c60862421c6030c1e2842144c289042d20d60da89009053311c57a916090330a3410c824d0d5d1fae1c291c28d3f3de437b44a594da185452f42798e4e510a13ac72502bd088e5368a55172a286210bc4770d5d079e8dd834904820ca20bcc1e70b3a134c0bc87eb06fe4aba0f3c1e7042e1c8c0bc8223166a09e413a41e7844605e410b87230d3e1ca440c86cb106a159438a82792712079c79284a50a1a3b5480c41e786b2079c414901905a6038c05484b30a2245749df86432182227c5f0937d1c8a130c1ec9488906b085c39481790e461a7c111872b258609d49c4941b00b611f41f292b1105240648a381010c724fe48594829a07620a213ac179258609d4972846e84eb05e410b87290e461a7c111881900721caca0d805b08fa0f94958883504ea3bdc0394835870e0e1447448198c5609e40284223842e1c8c0bc869f0e521384365862b00a216842d187150e22224c96493a303f6088c8ae469f85860dfc5ea818b0d3d09e62d085a30e2a4b320bcc2170e4609e40bc8bd5189e1fe4852417984f2085c39181790b3a2c146278bd50ff242ca0ffcc73170105e613c82170e461cac0ff84e117aa313c0ba8d1d02f21fe62d087ad880233a4287475f89c2140e31586ca82f3002c0154175837e05d40bc84ae83ff09e410b87290e461cac01c88e117aa07fc2818eb50ebe1e6e85d89e48ebf42ec5ea898b13ba27044f381bb08d219147cd8511155e1a7e62788128a0718f48ae91af0d86140c25645d188d220ec4378fe30b86171462585730ebd09e613c8051190217422e9c60112a9174610b8729007209e447085d30ba1177e3058c2a8ba301442e882758e4201440c5826d91d209d413645d380a20a1c2e8c07903fe46ba143d25b07122e6c8504279842e1ca4391872b0b3a16842d187150e2217442e984e1214a4a0c3658893274615148ae8f890446083468e422384460a1c13c45d38ba618c457445d389c2159444985df13ee27fc50089f321860f642e945df89c2224c2ef869f0f36190c7ca8645128220b48ae926a8f37224c2b2808b238e228c0988c7d0a1a44f42888cb5078e219c3bbc0cb09611a7e93e863189c22fe406b897509c22a3c17786ca8bbf13844f489eb13ba27841ec89dd0aca224c4f386450ba73e5c28893a28ba3085c39587290b3a1c8c2b285a10b46518475a86311602174c2ef85d10ff1174e2e985df93ee27fc4ed89f30eee26322e9c5d11316263c82a808b238e228c0988c7d1d0a177c792850c8ba30b9c0dd89dd08d21eb210bc2170ba63e2c36380510b42168c5df421797aa308c34f8e050ba21e6c38c948b0d0e18f410b479b8aca16742d0858d10263d6c005905523664a0455d800d0eef06ec1ec8469126a1b1668785c28ba738142e946319e9a439a2e9c2b10c62315c2e886c70d92014c2ff80510b42168c2e9871b0cd21a248528f5b001646cc9408abb1f2a30ac006469f8ba2314a318c59d0fd5174e2d18717071209c42e985df0bc33c9418586408bbf509c03a45d3a2ba13fc253914d0c8117466368bef0b46174c9fe803b0ba23c3c8ab881312c251e444b85d985d641522e8c67d0e362fbc2d193fd0ba24e24702909705e644522e8cbef0b1a19f438d93fd0ba209c413588610cba457418584ad09c223822e9d1231ced174657f871b0b460e222e5ce3b1335140e18582ee8013002490744798e621b1223ad1ab112911ce3bb81be88971b3c6778706888750ec194437186d627ba166ca6f14c2185c50d40b580b2376a056ca23146629848fe8ef8802300bc008858d17de00bc008858d015a02d439587190cd23f0c46a868707060e049408b89294e002c7ad90a52366003432290de842f3b6c40982e120a905b63c88bbe82171cd43139242802300bc0088589015a02d40b6810b15fa4e820b6c4d7022f1cd4364410b805e00442c480ad016a044c22582dd075903862ae89a080432ce46634011805e1afc010801080e32fec0708a1080430b340108681005e0b3439a80710042330c1358271021605b483b8116821736cc356810b223503863188a5880e30084166868100421744166802f20ce1cd4038856501c20d841bd826b04e2484c90686cf0e1622ac5af82170b961b2210bd20d0c8636ac1968117822e01d20dec6cf0e162fc46d540e199860082038c021059a00bc39a807101c200bc03a847315b5038641a91bc80e30084166802f20ce4fdc03a40218ba20b3401790670e6a00841b880712712038434f81bd072211e429d9454837b) (ReplayFast.packedGroup 6 0xf2c38f4149814205241e58539155e0b440bc801d034628e413c8a71142e29945358a0314ba058c322866924762bbc9aa42d1829214e45578179003a4fcc344816382f200740a48539155e028413c922313da29c45a6813114d60f2c5018a5d0c8a471a0a4c179003a285c5358a5308d2299430583cb1406028452e81490a22150c53886d30c8a2454a55414982c6007405081790a12052443c41638796058c03e887510b5058e0bc801d14ca297450b8a6b14a611a430583cb140602844bd88f327e61a241688a3907b2058c38f8a7124461444369864513da255467d8f970dc60a6c1da866d0ae6227c8688cb1091649b21e5c01d014205e4a458bd50ff214dc0e5cc4f27e5007600e80a1169a4b7c0e542ed94322ebc51d4275a5863c8a10bc9f313fa4d544fb41cb8142007429c8aaf0e3e2f543aa401d814205e413a867d003a072c10b824580f64ccc2a2915d0a82371423b86af048e09146698072842f072c13a82ed0cfa028438f854522ba371410b826780fa100403b864101a241041e5421784ea0bb40bc801d09ca085c44f94a711163d6a0e5c27505da05e400e867d04ce364433d83e3039606a4592467b8cfa2abc200854522ba45246e284470cf5072e050867d1b22072c705426784ea19f4050872104ce0e1c53e42678e2209d4176826710861b044448b5f0fae2abc28893608faf09d413388430d8222245af84e585da05e400e80a11a061c7c28884e5042f19f40508721039709ac96181cb0a8a15046e2821684cf1c440bc80a104ea0bb450989d113fe296430d86c111122d7c68a8511155e3d6c96182668e23028413a8d0327910bb60bc801d014219f4a4587f900b6197423b86af051a0bb43904275814205e413a8711104e1f5c48288670d82224463e892110ea01ec0d18511192219a446a8a1513e64a3c50848d590ce1b044448b5f111e21cc5b688d490eb02843eb817910ea382a490c0a10fae511c26a89a114aa28645368469124201ec0d185111a11248605087d702f221d4852490581421f5c54780a10fae05e47ad88758e7a42a2413c82702f20284388890504ea216c43a8921151f02840bc8c9112eb01cc31c89358292143a490d12f23664a040058abb1eb61b4c1ec800d08d2219c5458889111e2d7c59f83eb07621a942888f950dc521d60bc80a1104e24145338a6d10ce2a2c4478875122b19a464849058a864b0c65441a38a120f8c0d18b2491ab27ec500846921861a42462ca3126aa293243acaef14322dec51d485b955e15041f2847d2561209e3888827014205e439e88750d0e235442d871d03520f8c5a8485b879a05e405082750e22209c39e88750d0e231443386c111122d7c46a866910b624143699364920b1b044478aef16f627da42dc0a10e22209c0bc873d10b64c9246ac27510ea1a1c03748c59eb635a443548758e22209c0bc873d01421c62435c2e913d1209e05087d78a864ccc0b147118142522c29b82750e221a1c627875585d2204a388c0a1291614dc0bc8c908a6f150c33093b285a302845ea868900f205e490181630e7909d60bc80a117aa1a2403c8c9102c74b0ca0540ef8d760c4a050c1790b4216340b1867d003a02846728a650a6e209c501827514e21c442ce80ef19520ec416882239e4a0f1c3208421044503be5328537142e28e41ec80ef04cd14de50b860514b903be1d88a0313aa285c00e82d101de0fac3fa8b8d07620f1c9ef8421233d0b46321923b159a2972077c45b233e3bba050c1790b3a16340b182750b4219f400e87110a6e0ec43aa85a30aca21d407788430d82222444782d116be2cfc897800b2502391c85991b324f2022c3eb83d90142190c1f5905f08b60b6c38a86aa85a316340bc859d0b42058c13a853707620b4433e801d0e221d5443540ef91ee25fc50c8a3b214a183c1ec8d7701421b0407189ef111e0e1457780ee9127186c52c487582c609d40bc859d0b1a168433e801d0e2214dc1d887550b463d6c168886b80ea0344257886b09d503de07b82d48eab168c2d0859d0aca2f549ff92811eb646cc40787d70142204a168c537076216840b18179003a09d42ce85a30aca0b4493393c900de0f3430786c1166e45b4321860f0d82223c59f83d907d6116c8cf8dec8a6f16842c681630cfa05e400e87110b3a168c65485368e2315148ae854109fe371423b867b8c8208fc357453780de099e54c80748447099c357416382f216742c6856502c623cc49d897b142e33945298a65147229ac129868907b2182c234843707d60ec4111873d1f164c3493d8ca922ba13fc4a081e3009a334c43c443788d2182c1ec87f3167e2c345ee8ab3107e305c78984c30cda170c2458187037617e45798c7e84473f6490784eb019601d20b1c1790b1a168c2d0856502c61cf433d8711086e14dc30787550a22088c360888916be44245ca93528eab16342ce81790cf632a42d085a302c61cf421b85370c1e1b044448b8d0ea921ae06b82bb106748d41e34755876216842d181790b1a1cf497386890e3609c42f0471182f216742c685a30b4215945ea8abb00164a047ad91b3001a183c1ec846915162e544478511167e36c4654467b82f2058c2c685a10b461cf453e8f8b00dd14de94082e91f16277221bcf5b05d23e2c4f442d18b4616845ea806e82c7150c0b186f30dee)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fcc1f18b25035216846c8445188a20c3c08c859d0396524c5b54451861e16740368750861f046403685e3061e19e4228880f1b2119e62f181190cab33a45b544779426215c4db430f8bc604640368af90b3a0074343840121522dac557818b15464524098851115aa1bac1b08f8d0cf60f3c115864114f6086c3608889111e22443e78b3f18fa11dc4458679061e19544e9488b94422a6451182d11412389c2e283f3222208048eb4813869a0aea2f3c6db03524f322f1c06d0b3a046470585e3020e4f322f1c06d0232167470583e316a203f48c345a18c7224d448644778b42280208cc01d0bce04642f3806d08ee178c343818b101f1c6439e84010d0e00740bc8aaf0a1e43140a18dc5203d1f66796942320e5178e036859d0bc6007423b85e70db60e1c852905100162aec7ad94a70a4e2a948c645e3803a11dc2f385e28e2319bc490469d85362fd223bc06d0b3a179c23b867b1a06007453d94ad22da01b42ce867b1a0619e43ec867b0d82499c4478b3f05ea273c6ec89c48cf71a1c200871900f61c44557850f0c821bbc91e9041057d0c3e14a832f061d11de23b806d1a0628dc2ce867b146a2a2c4478aef0c1246cc1c3880f0e4119ee8b7847788ee19ec34e871315024ea2407c66929311a760368d0308ee29ec360888f15de19ec334949900da16744ba8f5a8cf701b42ce8d03003a1c8448a83871eb62a2c4478b3f1576002c828882d1bb24a0223bc47700da340c53d86c1111e2cfc17489e513d219ec4f545e78b3a01b42f387510d3a072a3a8caa327e60e0c4078a7c8bcf167403685e70ea21eb6161837f03163fec409475180da1eb43a8838315b91d462f3806d0db71c843a8871c8bcf167403686db1546179c8d9838311152a8e3438aad0e31222e0c587212366203e039863b17891b6e161837f031646248fc881315aa0ffc0a5850a8bcf2bdc343866915b201b468186dd0b3a0c1c37f84ef14f61b044458889111e221c5778bdd0bce0e0c36d8f5a8bcf01b436e859d060e1bfc277871d15fa179c36dcdbd16662ddc23f8abb20be002c2b7871f101e17d40fb8aa3153e1b6c8094afd8bce3d6a57bc06d14fa1c6456e8aad88022ab256ec59d26292ab655694450dd608943204ad98b3a01b400e8ad90d0e414468f85e780e6179c6b34ad980da167400e8a7d0e421c648288401155a143c3758bec959f0e1c5df4acd870e4bfa555cf5b06020e1c97f899a954b2d846234a99944e006457c838720a115be1ee856e951f3ce45bb86930d22103c4804a7d87061c82490c1f70be924561c39246920b00a40129021124515be2b78ef891ab1f945ba488b805200947ed892290f306ec4c74875a3ae0fd241ac3bf20551f5e50b83bf14b91dee5108aa51499167600e80110ef601b42ce8a3917aa007403e944707c613b48bb8b248ef71a2403693f910d61d544448b5f00da2f543bd868927f220d42ce916f1b220144135807d0fae21d4045864324e23b7435748758d124fe499247d780da1f5a42dcb5f0f9e209a41ac06d0d121dec648482786663a8a3bdc06d17aa1a249fc877b1b2209ac13887190e2249c41ff8a7d150a3deca3894a515a91f5e34493f925a91dee036868927f216748b747118c663bca32ac9c52172273a2d0c9f513f627f485c89f28b3b007425b859d17aa04622cec06d17aa19542d0859d0d0a4fe443593250e22180c97b471188fe1b0444487110d8222242938b5f16da4b523aacc4725ed1c466ab89fb254627922d0c06d003a1c4434285a08e3f15cc7e8465580da1954388c4b7003a2f5408c859d80da1a249fc8a8d003a12dc2ce8bd500da046453d868927f22b2c43586c1111e2cfc174867b93ce37644ee46558d0a2bda2d0d3f92481167600e8a2900da490416dc68927f101b600e80110b4616840368abb0b3a46cc00e90510aca339416d90a505d2204c89782f516610b6e0368ce50b42168c32a90b31c8e0bd476d8a810e2a0b6a32ac5a10b464c52308ccb5279d0d2e0128c7e80db01b400e801080db00742ce806d17aa04642f183850caa28d41a5889f170e1b0430890ad135d195600e859d00da15945ea81190cf6178c1c286550e2200742b2859d17aa046403685e30cf6221c5ee8e9701c60e1416a46558caa4dd444f8301102a2f844cd8c611d2e42b405880e3234519ee00e859d17aa046433d85e3a5aa21ac2f1871190861b022f1c88916be0ba44f7917916d901b62f1801d0b3a1c4453d871f070a2f5408c806d05ea1dec4e4406d803a16743888a7b17aa0464360888717ba1c7c1c2856500d91c7e00e859d17aa0464360888717ba45bc00e85650b3a2f5408c847f05d24c4a388cbd50b3a007408c92410cf70e143bd94ac8a6f0bfc4d644e5811627d223bc01d2481104e421889314250f2e23483d5189620d42e142d1a7b2289a145ca4f1442283c9d88a30851341dc15d4279988e273a133c28b277109162f98a66834732fc2fc417980f610048634163a48a29f44ea4149a8e23dec78840a1882610342de401d803a052433e80a11fe100760bc801d0142052433e83cb00a2058c03d9333048a15148ae854113aa371423b86af051a3bba0b1c179003a02840a48d0314e219f41e58a0300a2058c288854522ba15046e281a30802099c32089d50436062c1b08e9a83470a249f941638142) (ReplayFast.packedGroup 6 0x26406082ad0fc9026604c87e480071b44001809723223d5421d83f899cb1b446724ce98ae2159c672c9f1003a278a669ce6511613336335860b0d371a6c5bd4cc3884e12ba660c4dd1d4932fe02b855e997715ac8714ca791322cb44884c9f94ea15ac5244c8f93323e649444c8d9a7a207262ec9af05fa3b0a627c2fd137930ee17e899698572654611c2fd136124c64988a74980328c451d8517145d22064408a3097f706941c74bf5912a02a423a4bf1a2f227ba440c5111476145c5178adb11012fb6173899497ab32ec4b64bc994422f163bd849a97831cbc831834d0dea2e2c94c844382e6110a5d7ca3108fe28825d2c57117522c5477c4b959d52007459b4b91a0fa27ba59bcb370cf628725bfcd6d245e49225b8d003093e2d4650c83bf14bd2d3e1b589e2966f19ec6c34b319326321451844a989524a4234fcf7121560c920cdc54d0d3d05de0bb819b037d2ca64f2856b13c52bde57b8108964b28044fe888313fd2c3e035839095bb2c3c56e4b1381fe2b62587c4d3161e359469980cb12512c3e02d83c70eee495a56ecb5b09a62b748368b0f01b52b7656c8b0115b92c3e9d68d6496034b4c56c4afd9f82017256cc4d315b12b762698add15ef01ec0d583e31ecd2b7608484af0aaa0f1a06dc4b101b602a456ccf5d16092ab631386ca8fab145c3ea8da08eef13843bb4aab949644e47b94aa58dea1bdc3308d6492eb29844ba8dd514e525e6323897892eb01bc5168a61102a2a944ba8a57155a076c4df8aab15ab28b42408aaf8022292a556ca61145a31cc585860514d12aae24d85271b3e29d24bac975154b01bc5308c7314de0b345558a57154a329a555ca69145a20546398983128623ec66393f100222c2c3238a4b03ae144c61c4aa5a13e2a8e3988b0694fb1bdc3308d5e92eb427c0858e28926b0f4c1eb8aa0840717ac3498c3d0462080c8db492194a2293c51f8f6519f2295a48acdb5149229542898a2a921b273c5208a4d090246fa445c6f50de60d3c6af485b809a460a407c5130ace298c5618a14825f035c2708a890d96082c10882d3025e4bd423947f9986a127a3d6c1ab0b551d2e5168ea9093d16c659485f88b5716ac00e85b08ab710ac2ad46798cf619e424e46eb8d8229c233dc48108fe28ba33ccdb50a262922325c6b31479179e3228ec91701178e0e985ec8b470364270915b025d16362da8a3d128a3272228c48114950c3e40b8b33167e20ec1fa91d70b890a1e39886f50de6072e2a88f7a83170aec83c80d9049a017207ec65f0df5029e2898c8a806700cc1fa406f945a4b84530406d8fae28a200ec01d002201b42c6801d00de23cc49d8a29014e1a1c20087f91f921c845018a710e320d84369872d0dd629ac51c8333101e11fc44f889918e61f345328a5d14f619149638b810bd21e7c0e493270a1e0ee4151929f02621d2c11583150f6a43a2053c06f01fa01b42c6830f1472007451487190e3a1a2433e93f307060e1c33c8a0313da029c53840fd80de01b4393818b140629c400e872d1452163407e922305b619ec33493f3030628e453283330da629ac4bd88f314ba29ec32292c724761b945648aef113e2e042f98e95039251fa07ec06f13da072c9f98287279a03f497c428780da1cb40378727031629c42c681cb27e6280c4f6801d145228e405387211f1a43240cf82e7133e142451c872714e214442ea8b6d0252227c058881518c1029e0c183330da629ac3348a5d14f6362453286d314d625ec49d88f314ba29ec32280a6839701bc03687270316280c4f6829b06c629c400e872d0b1a01e434487210b461fd417289bb00a2072c9e682e7050e267c0929446839729945148a39050e00cc53d87d71626285a0c5c06f17aa072a037c06d0b1a192c5b8864b00de1144036858d1f16062c38c867d248d1146036858d169e2a32037c64b00dd0c3e036858d1b7e0c3c7f5406f80de1144036858d0bce3e2c567871c88a301bc036858d17aa1eb42f1406f80da163454084510e3a01bc33cc06d0a7a3f249fa92288c9701b439687270c961fe433c8a0114da203c44f8b870ea329ec36046eb80da16349b346798c9619e43758751151622245af880f96da144455745a38da6168a3a8c6eb0c12192c3fc86790d8222245c6932d0ff201b403d858d08021cb486189fd0bd6074c876850e8dd7192c3fc806d0b1a19e420089ff0da629646d38d628cf301b439387f900f6163420082f50602275c4d090c7228e141c06485d70baa04a2325c06d0e5a163432582db0cf22454923830125fe267233dc06d0b1a0b6c9e681071c1519e6036858d0c960b6c33c8609177e472c1c3866905a607ac2fa8b29151519e6036858d05b62aaa325c06d0e5a2a3403687270bc6179e99282e913b627a4545888916be022c32289e68bc72f5462793148b4701b42c6885a8b430dfc38e459d8c963f522b1ce4f1a591146036858d1f9209dc38e430fa52a36fa0c5c5a31ad105e63428fb880db0074008806c82331ee4260406d823201b42d0859d061e11440bc85e727e505e600e818b0d0e10045b58aaf02f2050c862856320ca407a2d0c30f08a2280c00e8a2914a604642ce806d1a0629ac2d0818b0d0e10048548b6b155e19ec1b0914902621bac4ea83cf0c820cbc14a8a5d142e086c98f90b88b430c3c08c859d00da)) (q (ReplayFast.packedGroup 6 0x273469189c49d5700442ac80a7128a3aac4ec8cd7213d3aee52b8d2314dd3aae0088559014e144475d84810ad61b544e68eab0a2231b452886c71792293c2ff88110cd62cb45868709068a17d275dc945139628fc5068c6d19ae29144ca935d1c9d3aae16e8b289d5327149d889c895b7151400840cf819e01ca45acadb00e511be45a807281ef03dc237467997c2205459b828b0cf24c42753c08d223d3a8e100803b05ca27940cf8c3a86e719dc1b987089d37145c7a38da09d131cb48864e85a6d629c2549ca9300e539de06c854f095d39ce6af90809ccb268c4ca896113252f8e5f18a409cb715ac5104e59941e15ac50d4e4f94c229342b58a4099ab278c28989e497c718545224077835a335203ac48717c501ce039807700ea00aa723c06f240d38ee28e91e49c6b28b428e8a4a9c5328a428e8a469c2b3cf42674e0b8af629226f2c6d70db228f46efc01d145d376e538844b14e5338e5228a3713a626745288a6d0ace06ec28b86d119c5323e5268a5f1c6e323a6ecca230c2a289a6ead01f0e4137464fb829b13c1373606b8dc989be35326d9c48121a136c600d8b1511b92f8e2bd8be30035361e213817f0abd35b631e8d65178d301e3ee889896e7186c36047978b4e169401546378af63732132c70704ca1c2a2a9c4690a2e52aa2a8c487031110ee5b9802a859b12048b441d18dee154c6e1418b9726357c32c86f5048614f433e8fb7205a19042a884028207496c38d84570e39029e1a6818b0f2e029a054c07d0721029e6c38361206e18dc0c5872f0e461cc46b6834d102602c406e80a900d6029c0e8839100f637241f1810283a30d346b690370e621c8c397818b0c6e07446c38361102602c405480cd15622f1c28880a7096e0b5c9c482b903d6082c36581d3180e10ec5258a6117fe0b34037848118d110ee6d8856b148a265450f8a41141a06ec21d4c07947e29345108c070902081a6d8cb99115a22c440a8c7d1b6229445ed8a4c9b6316f42df82d10376128c4cc8d9d877e263a5ccc70d1b621c2a053cd9d014e0b5c9c482b904162e620e8c1d1031618dc81b87230e6235b46d98813016203345588bc7133629a45128a4f148614440dd84810ad63c326dfcbcf093936ce0c580d115ba22520e8c1d11469367651e8a2f0daa28c44a28a1d0a262cc45becb7d1071074681b87310e4618dc4a2818b0e5e35b41a68d8706c2074452b8a4b1346121c0dd8797145a144c2df883d1b3720544254637a06e1c8c31b4d8783160d349428b7883a32514049879703a1344617389e28f2f034415d42cb880619020e8ca4f166e0c1c52186d5003622b445588b117c21f8c63e84bd144a3a4c28990d71be613dc27985bf086604ec1d581bb0f2e26743f78fbf07c1062e6b6834d1b0e2f1c0c582bb01ba3442053c5cb128a2cdc6cd81d113e228b452580a7134507460e882ca9b37265c4f28d9b12410b2e50f8a2713be367436a866b12c1074616589e30a26074400d42cb85ce26644ca899d17b61b54843866b059625826d8c6d50cd629126d3c05d01b20aea0c5cd8703162f1a6c8c99b14c6293c62d8a129b1342dc2fa4d879ada0d346c3903d1b1208946b24d89a06a462a6c3c543002135b61a682bb019201dc03a8073001505461a6815099f311a47334c2d99f228d25dfd2f5072105460a8907a83170d3432f818a95772cb43ee8fd694fb20ec41c87e3165a3f5a4b4c51311db32d4445cbcf1ad521fe3228da090fb2f640cf8d05041a00ea43dc56b04fd20b6050849a8bb300d4a0a424984920a4200fc01f111510963dc8891188d00ae005887d27e5007e5698a7c8017002c2ec8abb00563b6c00f887b20660a1a00fc6dd003e1094476402b977e4eba00fc5d91576007c94084e320aa002c26e887f005646cc00e8969090e1cac01591b32166259482f80e90016109400686c70bfe3d6c41683d9077e30b478d881d10422e345778cc70d1e2dea00fc5d9003e2aea4b0c8dd0af6396a44ec4870daa15ec69a45d9a50200ac8d9800b084a00347ad860b0bb246e4335924a8bb3002c212800d1eb6182c234802b0b6a16ac8d9801d12d2159c80a882117c221cc41e85bd0a22227443d8723103e1bcc33492da8057493c01585ff09ae2aec0058425001a4a04234925710fe3d6c00889690902144c2ec882d077e304424d864911d3191c18745d9a49e2efc82f84db0bb100ae5df905f249e136c82a8d6d0016109401588e8884b4a04212896120a935b6175947892c32efc173905e92531cd426e86cc884b10942708aad001610942708929177e417c015889712c1208e1499474884b002c43f882d077e2efc82f84250e5e1cd439490a5157646e4a5b8d690022208a6b4c481195e25b2212cc6d177e10926b3c2931dd9358e3998d558a9a2e4a6a6c54d095d21f600582e9177e21f269ec6d50af619ac6a687069a730f6476f88829a3f1b2436586270e71347625884271a65340e516852714e933fe5a88f15149133be36a90690e0d2eee26985a301ae3eb20cfcef51cd6067c239443b88d20efc4b3892711be10ec5cb89f90162204a572ca1f147e292489c8c508877185c23483bf172e171405d883b107231dc59686490c8e2eec7e68f350ee10ab657286c082cb259c00e898281332d7c59986d10902401c371849b0476059420a874d0f06) (ReplayFast.packedGroup 6 0xaa08cc1190f6d3c3653a8a57149624c46d08cdf1f7d19fe33f868100552f7e52b8a2d0022292c2898a6910fa28f44a28bde9dfb1cc43794ef79e8e1b8a779c6010cda51dc3484d8b8e121d6c455851d16be29146c58a40815301ec0544eefa65629ca776c0dd05753bae21384b09dbb0dec7f24edba2ea1cbc2aa90629cbf01ec03e838e8fe729bc52b8a1b14d21fcc516858d802216346fec51314951fce51e8a1b14d229bc3058a5708d213843658a611bfa29a41ec83b107d61fd43f98b8d17ba50f47d48a4a9bfb295c51e920f095a292c4a28511190f397c80a4c3987720f0400b8cb109021b545d6866b11061e7ca258707039a22ac3f18f5509e6028c21c8dfc986b0734300851b0a3e080c7c98c350bd9080e30093f10c92080a61ac1cd054e46da3e2c4ef1bc235ac73188110f8a28025cfc29b27d9072e84081cb03a12cee0f580e305ad2b96173898e94fb0804240879f18e618045db8cb1289620541df8b0b0bd219243238d6b0392144c28f896b14ae46dc3b3888305320f4c3a346a78902185c1df82010d1a1cac398913914ea192c47b897f127e2684533866b0d4e22b46398cb10f3e17a42f682450392192432383d314fa147c4bc8b3b236d29f61df8edb14fa044a353c7070e1215941b58e6f0d4d29f663988150bda30d4250490d907a20ec40a8b5f16e230cc80348038dfe0044401856b139629140538a0d15ca393a401c6ff0022200c053873919ae2434490ca15143228441198a12921b44dc37f890d1b3e398c4ce8c87185924365228ae51481200e4e589d30daa2e2441c8b2d1d621c1a19ec0110a221564053833d0e5e1c8c3778803138e274c4e689cb13b212042b58a7d1711200e5cf890d0a2200442ac833d0e5e1c8c4018a3f1eca12044908565211e295c52884db17b2283c2ff8a4d0ef6293c3358edb115a1c241b58e6f13c924865cf8011121a28fc2408559067a1c8c7b288030e5e144461c8bd9141e17fc526877b124222b476dcc73102a1e7c58582af094130e65cf890d132e02f40088a3f0902156419e872314ae3d94377872f0a2212744088b2d0fba13dc098832506c22e64527490d802214442ac80a7067a1cbc5cf8c390e46427c486856b1d570bcc4ca4c39973e200c0088559067a1c8c397851104022f642ff8ba11c9e3aac2b588df12ce249c5228a0d148619ac23483bf194a19243238b6f061e31cc61c4eab949629bc50d8a6900de12046b5846918d230440ee88e8974300445d08a6f143625d441e8cb4974317fc5d088df12ce249c5228a0d148629043358469077e32941cd86490c8e31cc40a8c39996230e458581c517592e8625b86d51742367c5cc94071c130d842374d9f94c6284c4768a58974322b440a8ba1185b28546b58a5a9743120436a88ab0fc613cc4588c7d115a32c465a891b11a62844509888304ae1e7c21c83ab053238225cfc8030022156419e87230e5e144448f895f11ae288450f8a27145a1b542b58bcd17b2282416885ff144628943358d2117421c1c0da81b9115e21cc6bd8e38900700442ac833d0e46251439780a70a22200c4e989cd139627244ec8b9f178b3ac48254b9f916231f45c4ccb5138921964328a0a92d30ca419181a5072121965cf8eea9007004459b8559067a1c8c4a286ef0e5e14444b488030022156419e872f148a294451b880f14b5200e4a283071712200c5178a31147a282c36a8eeb173e30b2401c803225628fa401c8031eca2192401cc9d1436200c5d8c66b20952e264a28307149e290c51a8a1314d23efc401883b0fc63f5a4b4ca271cfe2892401c6d520ae22b445588b1102a2f843f18c7d18ca2b7c7848f5509e6414c6f985bd02760e562188802867b00442ac8d9f072a00442ac833d19ae2e2475580a70a2224323b6c0bd03762ec4251439580220cf45c489691d56144451f89e509022f144088b2d08de0dfc490433d97123aac2888edb17123aac0088511067a290c5318a35142611a47338edc867b004459b896917123aac2ac80a70a223bb44ad891b11a6285450689dd138a282c3638a110bfe0cf441e883b107220545f08b2d18c2126c00783b901c633bc16a837f14350cf682b90af1be6435c233846112020cf44088817165a2f745648873001e4fc4071893905aa19bc620837f27d50cf686b84611be6119c4808adf09360ee41ca876d27e231cc19e476d8eca3ef43c4885901e21ee4007433d90e24fc4324833d0eda2114349825f17ba31fc0074eed9dda2b0c76e4eed945e3bac41e88151ad628ca4b4cb891d5600442ac80a70a2225a466b8edb05ba27444e989c5193a2722775ccb5146d3b765198a5b193a296276dca4f1462283c5618a4c92d32e2475580110ab2029c288890d147e3d944e68a0f09020a4c9f68a4c921b3b6c17989d3139627144b4890c9db7265c4ce8995131e32d441e88151ad62662668cb8d16663342765c383070200aa5c4c0111d560b445048a27144214445128ecb13be2e2473fca09143e288450e8b371f7e343c60b4b8980223aac50f8a210a2239fc41c8b2d12da28b48548b890e3a1c6c768c6890f2d3b2e0088a1f0b7a20f441c8be1165a405450e846f06c20dfc5cc8a2c9d5700442b28eab1442287c2b58567145a287438e90a917113aae2b28eab0e321c7413b83830d0e00aa762c9d31312))) (q (q (ReplayFast.packedGroup 6 0x1272759c32d1d1b0aec064c0c900e53a1e2bd8331003533ce53686d1226a330e00e8a44912f00ec44b85d78bae335a3bbce6f08a62a52006c00d0eed0d165f2834517810036270800d078e032c66147778eee00325ddc01d0e56291428b8a50837f0d845968b98825b2a941a78ad31aca1bca06ac2d5025a04ac97a80d5037d175e26d8bf91776175c6794e6181ae3e8272cc4d3155923e61b588f89c673b242f74ce993ca33a44f04e27902a127a709c17b04960adc1ab4e07870600aa6fec6d51cc5361602a8aa314a1344e2c98718811b36d40468c1299e3301c27b4c1f983e126c6ce899898df044c17980e181c2268a326c64d068236124c3c98705e6381a61bc2f31395303e2d2910a97bf22a49af4ab594da268452a8d231431154e36885528f771a1c344802a8e5f37f45164695979e348a0afcf4300ab015461b86270e5e057c66b86c909a64c622ccc0c51351057e02a8e3302be30dc31385ff0e5e16648339063181e28845048a1f144a28742b383d91a5219a432c8e6100b62bec21186b128ce0a3a2ccc055186e189c3978599135227d4702885e8b331eec34a80551c66057c61b86270bfe1cbc6378a1f144a287436c8e270d9216645838ab5144252ec5ef4599943a139c2cc8f1b22d228b2637c15f186e189c6378e2d18de30dc313937d186e189c71986d90f7631bc722872f0d2a381467881791a263b6c3428af90aca305c3dc89871aaa381e17e89a49aab0a543db4987930e0bc44c44d139f6e2b3c7b94cf1986e189c637872f1aaa0312637c72f23092f061ec8cf1182d1eee02a8c370c4e1cbc504918529111a563dd80550d2a30da3ddcfe30f751de63bc898696974fb44e2418d83fa0b4a02ac72f031a2d2c5e0805502063ebc8708f9a80ab063461b872f02f2015480e8af9159d01560c6872f02f201545a584931e224c5a5e0c055031a2d2c249872f20ce4c5a02ac18d186e189c397805509261cbc5e08b070cb2057c3978c2b8dea349c7304bc1831a2d2c249872f16123e8c55ac72f23d245fc5848b4b02be30dc31381790de20a3c73084230d621a0c3428ab525fd01565e080551f5d11d61bf82d5035646520c6c15f031a283450d8475131e30ac5078e590a2606ec7da85bf014e20e44f98b2d10f530ae61b8627031a4384a4444759c2630dc0af818d141a286c36a8627135638cc3978a0f1cb2144c23a8bc128dd11d65078a13142226ac46989f304fe335c45688b114162f84658879f18fa334c0f782a3054231ba0c6ce3302be1cbc0c680a708ea290c5258f891bc230ac66b8e13145e2f9451f4c2b82be30dc3138c2a8edb0bf44ca44758926063461b86271d0e1db423a8e870f7730dc31388e08edb3a1c0c6876d014e057c61b86270bfe1cbc3dd90e1128a381a3ddc493147a26fc53489a32726344c3fa8cf7171a1eea743c18d0eda029c0af872f19ae384c4a28e071f91384e3978b069c0f31fc5278a3115863366288908098ff124c2898d6b10222cb45ee887b231d1db60538e3302be1cbc5208a5914c24b1436a876d160e335c5268be514651db661b86272499063661b86271c261cbc0c68cd702be30dc313876d13623a1c4e5476d986e38cc313872f031a335c74686d5077e31fc4d28987017a127c40887e11f1a419c83189b30a2215ac3b64c7f986e189c397818d19ae3a34178898918fe16d4289856b1ad62f3c7a64c7f8e5e3f0a0c6ce3302be30dc313872f18fe06349ce4c7f948228bc4d88a4313960efc17b81db132a381c5838845128a424a0c6cc371f5e0b0c719815f0c4e17fc3978fa520ce418c4a285111c260efc24d8811102e2f745648b3f120a3f1493c8c7f158606340888eb298ff28d466c89c8831b1b541df849b10221f747aa8bdd165a3fbc46e8ebf031a31fa7d2cc370c4e1cbc722857b1f5a2c1ca3d8fa526f93eb67598fa5284938ce0af8c370c4e3eb47f29001201a1204719500da00230dc7d68694a00330dc0af8fad0c4e2cdc3978cd720023e5423ac46308e940060af8fad0e5e2cdc66b8fd7186e189c17b8fe49cb7396c50f4ff1948612045124feb941a12045044fe9948212045114fe5936212044d64fd7932212044ca4fad9f5a134c7eb4fad8e5e46140af8c370c4e3eb47224fe389c23f5e39786c89fab278424389e29fa328f42438a4a9f9328f47d28a689f8b26ac4d78c17136d3ebe7d78c370c4e3b827e1cdad13993ebe61b862721953eb62438e2c9f4b45f4561415f8e5e057c0084fa382063e6e3428edb8cfa3db2607c72f1db6303a6b4c5131ad13e6617589e29f2b272c24089c69f1b26a414a89a49f130da44fc40af815e01ca7b9d0231e2200627b6c71b035a1c62342c02b0b561a1457f4f5d93fe27cc60889f4820306b438d402d820200b2228c45114593d6e51a857b14853d5e7ab8a409e9b32144e64c7f84ca31fa7a3c7e1108a20449ed4f3f8fca07342fc4d9d9b3a2642739c2fd13511d5e3ab8d228ab71bdc2ad86f4849f1cc41274cd399a609fa127c2871ce6093c0e84d0da1523e2c686802a9bf327246fc85711e6700744ec4c9d8ace3272795d07109ed3c7e84e827e9cc31bcc73086f49e3b0a3c3574f1b945a19ac8708a26819b03340394f118b2e3c4242bc62310ad2a6622b85aa8b331a347db81790056166454c4f178ae2038c6974f118b32) (ReplayFast.packedGroup 6 0x22bc43988b118fa0d1c28c8b25079e18046bd8be100ce233c4ab891714fa26a4a428c6b050607bc7948b590c921a5c4fb89390ece003c6de87a8868f27fc503866b0c0235ec4678957122e16fc2de81bb037206d4230898d120229f434989a90c9207bc49c406793ea00444fc8347140e169c4c68b0913f6144c2b581bb0b7e20f440a806698ff15ac28984810c022ec445688151872126a584c011068e281c4ff89f913ea27f44f98c7f13ee135c08b92bf168228122d3c5a7161227ec5f99480961340d4a4045a78b4e136c1a389ff13b62c2450292bf0d920acc39a80de9613136c53e8aa301bd169e1a38a0713fe00444fa89f913fa27dc63f89f2868f00444fc89fd13fe27cc67c8a010b4e28143918347131a2c2428886f320c24f12584c98d13ea0efc2408c110936190c599883b1612348c4fd4b09a0360a1c95545a793ea12044fe90c30a3a3d721a3ccf9140227cc00889f913ea27f44ff8b0913f6169c1a389f68b4f144c7a0434799f2169c1a34cf993fa00444fc89f500aa281428e8bd30e5227cc1df848113fe304424d864310222f743ee8bef0cfa159438d84f3231e0fdc938902298ff15ec3028ac310821474335900114092fce2d3862717e632044fa4bf393fa169c81c89f90bca281c2b582b318fe27ca2d3d03513f640e44fc8a010b4e29f43918cd71c0a27cc4fb89f519f227f22d3d03513f640e44fc8a0517a6145c2d3889f2579169e81c89f9206a27ec5028517140227fc639881517c227f486185a71386331c4f983b1202a35ac4fb91d313e929f64ff8a07207227e481a89fb00aa2fcc4568cb1140219ac6f089fd20762b744f98a7d13e940ee10b89fea06b27fc58490351546281281cc9ff003a00442708efd140a347c81ac10b257d3bf62708543241e363679293a29a9b18c40084bf39bc215ac7cd45a793fe28148618a0117a62aa444f8c73198e0ec44518c7d114221cc5f092bf0c0227cc6f489f50b4e014c4fd45a7940a27e42da8c4d0a2e40543348d2313ee2634761906d1182157c02d842b083a0b746ea89db017316942d380b891fb23f45e9ca050e1e007445448fd91fa281c3938d8c91fb27f46f0853d20763bf450188fd0e662f4c37d8d4d138651c41ff935113ee27d481a8bf3207225326a6c2a51a4e353247ed03b11fa378281dd03b14061cc45518557282140ee32f8ab105ea270c7bd9199290d363680d89db0aae36325f9d03b206a2fcc9f2503ba06a144436e88cf12ae16d435b86c111122e3481c93070bda17a43218239101a1b548168a06a0730efc4f950378d6e2a0e9f28a82a06b186c4f94d4da242378429e86d71dfa40dc5014bd38dae3784890903513f62f4c2a186f31a9a3f3c1ff903785ea40da6a6c543209a35342e694aea06f51c44e14bd395622f4ca4350359bc2448436b86ff0d7e16d481a8fd9206e2ac40bd873b154940de2a191fea06b150c50086bf076247fc32189fd0c2a18ba819c617077e19241408c7710de312a74cc6170c92076474c4d418902350279ecd051fc607ec79e503184025232033c4810a26126c4f983bf13f9000e24086d109ee13cc001813b00ce0fe2811c5a50b4e44ba614d44d18521dc26bac36f1ae94086339943ea03b21fc50041b38aee06ca04ccb330132400a80dc727201b10ec7c58f110e39400602a8a009fdf15ec8714fe5805a04fc0574fe389b239ba7e4c7230e353ef652a846914d9080ea258fbc8093012410148278da6209a401c5b510051fce02a87f29b171b3c6c54fc58dba48125d0cba114e93f0e37f94069e3708cc87f4e5d896e3c6a697c5711a5d33ee00e8e5c8d03182c67d42238d02088a3a8c6bf0ea10ab629382ac86e71b5c1b947118c024fc2068c6010e2101ce068807282830504039413f827e01ca0a3c14700e5031e06380728197032c039414d829a01ca055c0ab00e5024e0498072870f0e1c5cd4fb79322265480389a09f5f090c32041238602048a7d6d13914ea53241b887089b53144c6d44fa580fa01e42d582da9cff289450f8a21143a159c73f4fa3949229542b38a3a99c700346714f9b8e0e09fc9324f8d801a26721b8c37114e93dce006921c92bb1e5c4ae800a825702c4071812a9e9b29540dd89a09e870b944d84f1ba8fa4c4c25f8c1701d2263a21dcf8b070e10ea76fc72b0d120e0c1c0843a8d131cac38e871b0d123c4276dc57b22e53b265368a751476299c524889d143136168f88a249a0733ac5334cc39a06295a641ca7514da53248218708974319ac52a8a3b14323b7c72a44bb91ae2ddc25d86c08287050c039470f8e1e23c4502480f93de0ba453847c585d233a2120c47f011d05460be8d650a860344120815088c71adc37184950bd105a625b85b50ace330c905416182c205a42df400d801a289c50a846309c6294426d8a37002229142898a630ace2b0c52d4463801a00445228a27142a298c2318c8314de361455185130ad61b2c52d880f0f8a28dc5d088029907320c231c463001a00445228a1514c63b2440e8edb146e0f644ac8fa914de445c5284edb88c62f62764cb33001a00445228a2714da1474240811112ee23bc7644cf385264fb2231c5ff001a00445228a2714da14746798481142a296c61683bf102a31a444f81d3200e304c19682b913a5037e07f803b08c6067c06f4ec98132)) (q (ReplayFast.packedGroup 6 0x19a49aa8a68a06304541a3913899fb33f434b4009801200427e7c32306fa0dec0154f23802244e2072c0e701ca2a82646cc8d1df13c7e5058a3b143a328c5194e6180e60aea6c6c2eb13e12c562698d33250e12c21d0cd75162a0e823fccb8d16661fe42f64c2d8a2630b2500ca1514c629145008a368b4713842d18e609403121c5e049099536229a177c4dd05de1b2a319c01d0c6614142a1915d029a08941948fa10692044a319c01d14de3e3450086330a2214e45288b0124163c7a319c9090c663f3c31249099b1a240c006906d09663f3c03992fd08023c8c87985aa9207007479283c725862c0402d89091206466a6c6d3c109ba3632811d4c914cd2d5e76f836116ae22d2282c8b5029a3b742868f8f005648c428250019d76286a7dcc4d709a600bc6da4c218c0629a2433c86718413e861798f8c9ebb246434f4b2b8c162caa76fd48307fe150472bc14d0a19390e2b38e43001d2ae63248ab89c771c6438d83810f2d2c167888e068a9f29147c68e5713a5152e35384d7181236b471d85c90a96153c5828f531d670f1c2584e3b9f06362e97e8ad89813135c36484d70d4e302487584cd0b2a17247c192d30211302626b86a718124704258803109ae451403d83e298130f1c2a580731f051a9e26b8c090d4e2fe48e98d858a960f1a353c01118122f642ff84d70d921cc40068111022a18ac11a8f3d075a3794490836b0d4e361452c94c71d66362a6c2c01122722f642ff800d046636126f2d13914ea29840378a4b0a3a2552353c73109ae12dc52f86a7149136166c290ee9813135c5a08c089a871cc400f4c09822a044c16e83ad17e63f8c395c59107c50a1e3378d4282671c647dc8f10822b1cac36484d709c604544c9813313c20a1c17089c8968f0efc5a38d54850f135c08a8edf026637440298de509ba287400e8a2f14161bfc5ca85b51c7628ec02a8287146e302460186431e7538ee6e880531bca14749f68c0882671cac09941158e5604cc08a4bed8a3a2db208ac4e321ce135c76f80530dfe13745ca84e3003a045402a8fa116663fe45f689df13c627bc1df8e3a97db135c26e84e3022a1bfc5ca8bed1eb93fe650689dd0db24a8a7d0c6ff172a20747aecbef0aca397208ac4e30b96007426b84e309ba1bfc5ca8edf00a63d7439585b5216e3e8472e8565022a0a6c7fc8b8d0fca2edc45486d90e32259c5068a1f0cd23f4a7fccedf00a6007439584d709ba138c37f8b951eba42dc7d081151cba15944298ae518c64d5208ac9df13ba278c4c583bf07b21b642608ff90fea214c1f583f126aa045434787409ff30efc5c68b330fca37a48f290d919b227ba7d0c4dd103a20845c68b3f15de2fb44ef89dd077e0f649aa83eb0d1e17a25f6c81d1dbe014c37f84d709ba2e54271801d05361f9436c8bec9ebb44944f58f5d053651d27aed31d146d2e8e7e4871d0cd22e8a67eccfd20953cbe3418e079c0e1c7278cc51d013136ee1b78dba9d4b165484c4e738bf2098c2f9495d8e523c3c607895c85df0bbc9e041618ace145c0b0430989022bb20b0c889110e22445af8bdd18fa1b9c11d87e3090e12fc0b085bf09221f9427b8187013e1d8c18491c49c731cb46b88f110e31239624083bf11c932e62438517197212f2449c8431125387e2cf859b005525462c289509c2328ac66b8b0714763e8c67cc9151585337e06b84e11c0a168c39a8fa0993b2cbc5aa4c2f8b7a16fc2088c2e991319b43478e111e312f0e5e186751ff131ae0e481de97e7136454a4b2583ae17b2584c675164129f62c0836f0e150aae5c68b5f0fca2e0415586e490b70cfc80347a988d61a62344c5771c3d169e30b8469120238e434c86730ede25e206fc4db01bd10ee2898c9c826710ec34440678a2e1ea2029c9ff13fa019c099801d13f2169c02989f313f61794500885b0e462fcc502898d0a2e21fc66f8d2290b7179450089f300a627ec00e89f91c0a1b244c684d313ee405440e8b5f10fe28140c693c48f53159c64490148b4f26a40339031271e085e44b88e0831b2a9442d90808267085c03387a913f6137439a90270f5227ec4d489ff00ce13740c689db0b4e27dc50389f307b204cc42c87b912b227e442fcea5278214e498047a993e6169c4fb8a070ae206344ed821700aa2f4c4ff89fd119e255c30283d91a421ea45f08cb109863c4ca1647a9940e085c02a85a713ee2f4c2b89399031b169c4fb821700aa2f4c50289ff140e019c4fe88cf12ae245c0c684dd13f627cc2b8860507b21a6c6908677068a2f8465884c3167617e21a2c89f28b215c44568f2f1aea1dba0c6c21700aa1b2439a885f0b4e27dc503821713fe1b2439a89fb0ae201545e989fd0c0e06344fc8487068a27ca0c6c201042e169c364873500aa1b2c3828903197a06322d3c21700aa019c26985a7022e134c3d4885f9a3e26a23d4d38110fa217a2d3c21700ce3964a424217940e019c4ff89fd14024afc3008a05042e27e42a185a70f5227dc56e84d320da4e241d890cd0bda4b6442283cf161a2c923d4c9ff00ce315c39889fb13fa34e44f945a793b6521481c9130842f27fc95f8a05042e27ec03383479546057a10bca070daa15ac4ff8a010cd61c1c4568cb1257e28140338347131a39cc56e8216868f27f450089ff257e2814503856b0daa19ac38388ad1962) (ReplayFast.packedGroup 6 0x51a204dca57014a026c41e881500de0484008872e824328b456a849a814b427c26d80a5113e1fcc53a8f231986304a052c9751435026e50d8a570136044426d8a3d0022292c3978fbf20723e3204dca1b134628b452b8a690022292c228872f1d76015404d832d1262227c40a8d6b14c1026e4ec820714c10196090806503c22a02032cb5f0da60cdc373809b0f9e0a541b48665243e071c0ae87e509e2026c5af8c9704721b4c19b86e7082e18c400a876b0f6a1d343cc87cf052a0974052813d00ca063c2ee409b8f820a5419b82b516be1b4c37381670026166424b809b1ea22d7c36983370dce325c20b81210c621f3c14a877d0f061e4c3a682c9045e047c530831706ea13c409e412185ea04822eec22d0cc904865af812103c2325c535864514b906765138645144504862cc8b5f0da60cdc373801d03c2048417a8e2882432d7c36983370dce14441d4872d104e164c2688b530bba06740908f82904f00740f082f5148e121c51c4653927623cc55045998da638ba1d4c01d16be1b4c19b86e703c20bd449e41e183c22d7c64b8653022a1f3c1d486430da60cdc3738511104e16643228a4d1e022902413c1150e522fbc33e871b06c206b4332821b0c821784227906d0d0907861d4865303c22d7c19b86dd14c2163464b89310c8a29bc3b8c62712510ea632981e116be0cdc1d48a4b200e28b21d4c65316be1b7408a83a88ca7078400e8a6103822e340088653095a50f4365465383c2138484f459994a23c0452243a9922a34520f0c7cf16be1b4c14a83691f76487c0f08653075200446e98a1e87530a545af8fbb1bce1f3c1b481e10ca60bc490f815d082e047c37f8631054a0c1c3b884ef0752230c29985b50b310ea61b487cf16be379c1d48771052a209c90f81311f7614447c784ef03c2057420b811f0c622e3436982a50c4e396436584dd09c216ac7da90b1030618145db87e50ec602949f7477196be3eec3e78369243e1dc436982951ba6380a3b8c1e10c4e396449481e10c4e0a545af8fbb1bce1f3c1b483a9243e057420b811f0dfe18c45c686d30dba0a944a28c0104fe22b45f08cb1190242c47da83d90c0a256473984c31a422edc493899501ce1dc2329cb5f066e124c7ff82f3200e00445af83370dba380c51f810b1f6d0ea617889b516be3eec6f381e107520bcc34687cf06d2487c0ae8417052a047c31386531902288a329d05b0ca50ea65af8fff0752504c0858a4c83c32d7c7dd87cf06d2487c0ae8de7082e199414a811f0c621f04369833703c2004c04b87670f020bcc06184970fc9078615a82f105e600540e38f8d0ed62aa40f0463196be1b4c17a897b1eb218c44bb8aa912dd3d664c18165022a3c044b546318c62257c17a897b0dba1bfc178894b0c4e0bcc494894709c2347a3d9c7b304b9374e27887e48d7b223c59f8f588c632d7c68a84930a3a259c17a801112f5070600e81c113e200446e986310d79374e00e81c128d111f63138631007221720e0c01d0b1a0704313801122ba32044d1803905e621744ec41c1803a29bc530858d038200442a18a750c8a14e452b854108fa45742498a69143614441e3905f09622c545ff83e507b2177c7cb86690aca01446e98225029a05b48fa80aea0bf00742c680110a72150c2538d1ea0b3078c03982bc8383004400e85430a72070282ac14d0651414e06492b288c311842b485bca00345dc0574eef8d822c9c34c462f8c5e286a6a0c32d057118be3178a6095030bd4539462f94e6295c5408a6f0c421b044488c7d11122d7c53a887f25da292c503862f00de47b417a81d314ae276454489a30376400455785110aca22d2317c6450c4218ba540c73b14e629bc52b8eef1436414c516806f1a822a0452550538e7606347774d418a2635026d4c56d1b5141461ef8439087e13ca3d2c2a10fc107863d281e09d8f3b1c3794fdd8e9a1d9c3cc8747074e3f72498d13912621b9c53a504382f602ba81ec5390296163c284503b819612c2805c24b02f60172606c14d0a1a303453b4ca7994e4af25a7c707169e1c227b4cf571332279c8058a32993307ac7b441ef83de19dc1b68c989213193c48494329eb7192c7ab8f5b0af640d61198a489c9f218c7278edb0ad6327c7f7c23314853b6e522856b14a138962a78a509b9714747f74b4f9db62d3a59dcdcb14390f164588c7d115a2f8440a8c6516ee414c7848adf078a3892311cd65069e089419480ab096107fe43f81ff113d175e50d8a3d14d20f645868bdd24422cec260458da7a24e4c81a8a2d0222175c50d862314ae40ec537858d14d140ee2eb8a1b0c46295c81cc05514ea28b451e898311f629a40088a4b202a3c6440e50358076188c270941f01a930ce06280528baf00ec9e88c33145a175c9ce4c33a7a226fc311849301be4e425e5d0071866400a557ca57179629ba311c62314de2abc6c6c4dd022d2abe3118a6f0e6a1b24516862314de015453a8a1b137e135c2718b95134629a400886131b1a292c28e82f313b233dc530806f03a631a2311c62314c123c606584ae8c4726fc3118a750e62072c9cd46238d1a286c4df86230c8a23c481a9039145a28f487d851d155d40e634686a727a140d626e868d0a0523c636e8a1b11e244e40088539264e4f042a583b11e4a28f42f4938d108a00ac58682270bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x25ec008896712be01544bb805f00c200fc031803d008239d4248896309e202f424b896b0b1b10ec4ad44f185be25ec008896709222cdc4af896301120bcc24b896b0a2636fc86b4497928e0b7c551897a89230b7c4bd826f1296021c031806100be010401e803f092225ac24b8b5d15ba134c2ff862712fe347c4ad80f512ee1bfc32281651896360c6d04497892225ac16f897b12be00444b3895b092e25ba248c4f105be25ec02f8061007e018c01e80411cea04543988735130612444bf44f185be25ec02f8061007e018c01e804116b6256c07a895f0022259c24b8dad12d5125e1df805f00c200fc031803d008239d4302826f0112144c1878d6a892303d4220c23312ed0fbe3968e391ae21a0c58243878a3a3192181c5670ae2059216fc97305d2254c1f78983003a0b7c4bb8301128e0c0c24889631cd634141c28387239a2be47388915088112461f78165060611464b580850112159c2e1883d17c240544ad43ef80c6018402f8041007a00fc73a830312d60214044845112c615c41f785c288a3018c030805f008200f401f8e7508a2183c4ad445184de252c17489530602251c68281fb1cd60d8437f830312d6021404486c1110e22445968c7d16aa170c24889670aca144445a8bfb0a110b7e16f806300c2017c020803d007e2a2c73a42df85d2254c1808947060625ac0428089112231f42e184910aca11440b285130ace0b7a228c88f066e18244b9433790e60cdc79c4441860625ac24883ef907a2e1c623896e86070c0c180894686070c0c17a894e866f19ac4b9430384de252c164806300c2017c020803d007e03d44af895b0c361b041df86bc8593035c54481e3234d09be13782c885bf3c1c4af426f80be018401f8063007a010473a826f12fe01544bb895b0606257c008896705be260c08a872312d610ec17e896319ae251a16fc2df12dd0c0e137897f06060d1c4b543038b6a08041818337034300ec2d1417589c239c477a81a102e90b7e02f8061007e018c01e80411cea09bc4bf805512ee19ac3068f3910da2cb44388cb1175a32dc0f589530606029c169895706c21b5c384426f85be258c137897700be018401f8063007a010473a860d010a256c1f7896b199a019c0b243ef80be018401f8063007a010473a83d9010e020c0448115130619ac79c8cfd10e2259c6a5801127820ec41f742df84de0b7c353833685bf0b7c6a5826f12ee017c030803f00c600f40208e750c1a020c044896b0882260c367866b1e7221b443b8b2d18fa256c3838d5907e615944b383cf1ece0042220c6ff02ca25ac1378977088220ec5af887f12dd11064b586ff02ca145c24842df85be253c137897700be018401f8063007a010473a860d010e022443886970cd6260c08a82fd128e0b9443e895285bf09bc4bb805f00c200fc031803d008239d4306808701120b7c438889f0d2e19ac4c18165022a1b445f4896a85bf08044ad826f12ee017c030803f00c600f40208e750c1a352c16f8953088211447ba86a701bd1146137897700be018401f8063007a010473a860d1a96256c7ba82df12a62c4c220c2f7128d0dd6240890c84df017c030803f00c600f40208e750402021c04282f1129e0bf4172894712a6256c01d861319be257c008896704de401c44f88a51a961d641d183611cd63dd2137c2e512a60bf44a3805f00c200fc031803d008239d4100832d07260ccc4ab826f06fe260c743847b12c509be16981fd00fa09bc7e7433785fa251a181c2f1129d074639881d085930bfc4bd4275948a36e451b41ed8c1e1b020e0cf2903da17e422083de827b403c2df409b813604f451e84d7059229bc0e086c8827b026c2c685cf14d2286c09e8a2d002211445258a61013629bc0e0827514ea350c0e58b07140e27644d18e1b055702f45a342758a3a191486d41c194c2286c5348605027a0044516809b0e62379209ec09b09ba1b2c04d82ab0e6229d409e8275206229bc50d85ff14c2152c5348645147a3f440e089d9066e227c1818c7313462e0406b93a6866f09d453786450dca0c5e1968e60860709d404d854b027a17fc7e8889905ce175c4f842ab9a36026a13ac09b09ba40942c6422f908a22642f5897d0dc907061ec809b0b1a080447d89430e6229d41558aa7067e214c44f92c70bf231cc55587e90bd20a4c14c83b515c104f604d93c10a7213747928cfb2745026e530827514d20c5c1178a6f013616341008601066e286c09e81c1241e3c94286814d274504f651e83d914de295c23489431306292c7e88945027a405469481b503762084337866d06050cde1178a6f04ea28f453a8645066e3c3450d4337845e29bc53a864514d2180413a8a3d062e026c52b81c1095a0ec42f4884d0ff6351450d42758b1a0c5c56e8274862f08bc5378a570b1a0804516801114961cbc2288a6914c2180450d806f08d235ac608903311d10b26556858c84eb026c68f422f8136163402a8d1e814b04b462b409b813613844d180a52985063e2b28274827b063c52b40a594ae026c27089a3037629a450d849317fe134c0528055027a063e5258945202a343c557413d8136029402a818d014e13840e0946900e60aec25986ed1205029604d8a5709262ffc50d84e1134606ec5348a7500ce292c0e080a50a0a048603982bb106612ca052c09b09c2) (ReplayFast.packedGroup 6 0x17ea49ac3bf161617a411c88c29267241c5d6483f91be20fc5204931a2720cdc69a492f922e22aa495c6bd0bf524a64e489cb12b22712493c9af136226dc4dc889d135503a651a8a43133603a44b04923a59617d2329c1f1227e1c1a19bc64b0af63d6c5224245a272299c042902327f6353c122402380460cda01ec03d0ca5247e01e8f489237008c01e8fdc878b008c1e24917807a3c62072c023007a0392489c03d00463222487c023007a3f9a486c023007a30ba143c023007a0a1a2d3c023007a169a1a2c03d00460d12485c03d004630a204cc03d0131012601e8048920f008c01e8c34920b00f44bc4903804600f46684901804600f449a48e9804600f47c945d9804600f42ec48c3807a46da1e5c03d00460f2a454c023151d1f6601e87d8886f008c01e84368ba300f401185d0869700f41a5488d8046310a101c03d040521de01e802316dd21b601e8e788443008c1104847804600f4480483f807a3f4a2e3c0230b8d203601e880c8b0f00f401185869067008c01e9338904f00f40119456904b00f40119414903700f40118abc8fe7008c01e8e208f9300f478d47c1804600f475e47b5807a008c6ca4773804600f46fa476f804639ea3b5c03d004622323b3c03d1ef91d960118e4c8ec7008c741474f807a008c7254533807a14ca3a6c0231271001e01180068e93008c3a4474380461d0a3a3c023007a39a239fc0230e8d1cbe011873e8e0b008c01e8a9e8d9b008c01e87728d7b00f4011876e8ccb008c01e874e8c6300f43a6404b807a012a306c03d0ecd17f601e87648bf700f43b145dd807a2bca2ebc9b7136a08cc4dc459999622f8465693551331165617380e08b2300f401186cf192615ec28e904b0e16099453e874f100a16444238ef9191a20741dc8cee8b2300f4011857b0a3a1b3c2f883db12120fe477b84f30ca21f7c45193388b1b184c5bd44f19f8a1b8a147c6b1237a0a3a099c67d0265125e5248a5f145612045a88c6889234c14501445594e6280c11489ec81eb03d45e94129819245dc0944441943e159c51043f191521b9a1f6c6cf19c900a62c885950055009e3108c4c804b2d9c5aa402392660fb40138d25289624bc42c87fb004a248c1f68027004600a448d8b5b1d5a247a0d1c5911fc5009e1f680251246009c014892f0346250c22083f1126e08cc5d6893f10b21cc43fd892b05e2242c56e891f2172246a1f8c441034624bc02a8735127e250c0128923004e00a41f885f910a62d7c7dd82f11f72347c4854441834624bc0138029121e110449b8735125611541f885f888ab015449f8943004a248c4298aef16be22bc22a891704fe21ec5b68565124e3ee438286ca88ab015449f86cf004a248c22a89270ad625b43858e09122511560088b57029a01cc2a081e722b911060d18943125e009c119866b175a24fc57780a7115e34ec48b41a3925e009c014801d0e4604543948927127e24ac49b8601034621fa012c025125e0fc6302891a804b0094493848719cd009601283ed9276246c01380290c1e0b862d886c0804b00744a183ed004e008c0148011004a4f041d882e1126e19ac22085fb10b21fec1f8891a8013004426e873100111106305891a85c324a40084025802200744a183ed125615c42208821104a2f8457787c9107a22b422a893700aa24fc64086cf120e2ea41b08025122609fc0dd80530b7e14442824025803a250c013802505c243f44878edf00a5115601380290cd617f2220c01d128624ac2b880250052130a1f6c027004a00a42ff83ed127624bc2fc885310b22e343dc8441123e1154493801d287a250c9e0892b0ae2130a22ac3ed1276246c01480270bfe17e442c87b9004a121c80a84c5125615ec08a809a888312dc48243ed8d7e4d1c49384870bfe206c75b4337853a1152181c3a71be10b7e50e8513146109be0a180ae81eb22a436c8a48814b37e44e6408980f201ec7e78968810f291402a8a46810b382c51d406380c63c7a041c80507f1018603089ee80c712f4646881d17c21dec5af883d196a283443f8a1080c33cdc4f3405f8c8a2932020c52f1bfd00fe490809a807b256c042896705be25ec008808727820ec426e849112c6017c030803f00c600f40208e75010602241ec83ed0fea2e34365943d01e9021e248896300be018401f8063007a010473a896b06064c3c41e8d4b12b649e430280f4810b02944bf849112c6017c030803f00c600f40208e75010a0cdc052897f00be018401f8063007a010473a849112c60b7c4bd8115130615ec04384dd12be256c28e8ac312dd021e16f897b022a260c22082df12f609bc4a585ff0c4e021a220c2df12f604544c180a512fe017c030803f00c600f40208e750d9a03d439a844088a30dac6d8433792d6019c4ad41658c4e3202043c08712ed0296248896305be25ec2288967092e0294398896b0606059402a897700be018401f8063007a010473a930f107e0cdc305895a88a312444b1805f00c200fc031803d008239d416f897b09e2260c08a845089e30b7c4bd805512ee12444b1805f00c200fc031803d008239d444e895a810f12444b1805f00c200fc031803d008239d404380891a79125e16f897b092e253c278824f12d513c64af849112c60b7c4bd801112ce01544bb805f00c200fc031803d0082163473a449785be)) (q (ReplayFast.packedGroup 6 0x7d44ca8e051902290c3138a4507d628fc08a8731206a026a1f5c1f5132a32043138a451486283452083eb013634e41198a2f15ba29221f5c1f5132a32043138a451482290c2ff8a0d1c0a06cc2888723149219141f585df189a28bc438884920d90fae0fa89951902189c5228a411c0a1c8c5248645036614b42958a0d08d217fc52184e10a22080446f866f0cda0fac21b8a2f07b20fcc2b986bd108e1d746258037091110de6c58d3287e711a41ec85c3086e0fcc0da80370ec21b321f5ca410c8a20f46398f6e83eb34440fa82f3139628340d985111482290c3028b01145e0f6437e82bd03a612cc1d885ed108a21345868bdd0ff617e41f581eb0b6e345c16b46fd85e601cc4e545d1955634ca0faca41147e045404d8d1b0e6a1cc40f98a44836706cc50f85d11c0a26540fa8c368ba307d44e581b3143e17443138af28ba306cc50f8a41148a1744524873115ba1c8c51f8a2f01362834340cd39148517465218a45148219140fa89cb0366287c7d3889f11462d7c6398cb118fa1c4466383b1141a291452082330136045451f88df1a4617444ca8ec32075174630086450ba231149aa81b5037217f4143461789a641b4460855e83eb06cc50f8a41141a07d456e8e5918122d745248a45147e290c30b8d23132a168c8e980d72786084421392970abd185e41e883b18e62d7c5c0897d1fc107d60fa81b3143e28345208a2f0c2e015431387710e5229246408a3f013644e44a28a43132a06ec173860507b2438c2df8ce113c6014c41e832d19620aec64c85f88c2f07d45208a450c2e045439881f30135185e5178a45148606cc50f8a0d147e11a40fa8a4111be0f6469c809b0e4629243228f970d0215cc14386fd0d96185c4ca85a301ae084415e46178c8a185c0dd87570ba20a045c68b5f188a3f84419c3430bf91bf652081f50366287c5068d3901361c8c52486450c2e237c27086c3132a00e40dd87570ba209ec5c6909b043107d60d98a1f141a2d6c3648c6d145e290c26e81f5031a29220faca41147e291469c809b07b219147cb8fed0bbd06ce52081b3132a07d451f8833141a31b466b8a430dfa2912419ca4310662914394862703ea06cc4ca8a41141a2f645178945158520ce4198a4903ea28fc52086451486405c506483383ea28fc0d9899504021afc0438a0d10661c8c04d8a43148240cc2348617077e237c7a0866b145e329426d8647061e21dc24d8d4b0d6e42e473183cf1b2520ce0d98995141a1afc04381f5147e290466b8a430dfb3d0451741f5836626542718b41036626540858a45022a026c52081f39fde29220d9c2f3139606cc52481f3049e28fa0f9c2f3139606cc52480a700a61afc0438a43141a07cc04d866b18ce348a0f9c2f3139628340f985650366292405386bf010e0804391881f0cd211a452083bf1486180446f81bb1a462e5c652883d0176191c6398cb1151e24d42fa81f513c507ce52181f3107a06cc52486bf1e0a021a0f9c6bf036629240438a410c020bcc4e58c73102a31ec50641b3941a1b7452088df0dfa291463685e50e6a026c89c8a43147e4114302948f0ca206cc41e883b107232c45af8b2d1786252c4198dbb0e1219dc35e41b3a08a1944302948f03760efc0d98c85130a2c14251849b016602ec24185fb0e5e1af41b6867703e62c4e89f8708960b204440a8b2d113e209c41986770e111bf652083bf0c2e191463b883b0dfa2c146918a3e960b1b74520811509ae44e487d8a2e8dfb29045568a450dfa290a579cc811d552b860dd8ce08c2732c472a42eb80a63c3c797871883e328bc0f882eb0c262f044ca84e1166d16862d08a8f97de2a3a56cca4715c2155c4e58ad91d8e04b419e8e0295b3291c5708ad913c6021c51f80550d6e378404d8d0d145e290c5798a1f1c0a26540dd8a8f0aca283457bc4690d892a3e7c58719151e1c72362c6c5182d2bce0438a4715c2290456c89e31bc2026c52186011a1a28bc7c58a3f00aa28348538ba30aca2a3c38c4ae1822a007c6f0809a95b3155c16e89ca95ab0ba45234acf80fa01e42d54abd8d9a1eac0fc44c18d761ae45868bdd09812abe4ca8567132d05a60b48a008a171594285894495572bdc56c4a8f951e1a1c4ba4aa780aa2b749cb4aa18cd219ac7e4809a953f3ebc80f4a8f8d160e3a545ca0d0ace283a380c0d70e023592540c07d0d063c724c1c05b197d25fe03984ae92f705a451b49799326316c50549778b5600ac94a871c92eb0e1456749739d3a27624b7ca4d190a26624b5c1b5108d03ae35e80eb0e5d1ab683b806a8113052c4b585090a8640f4a028f71003a25bc39b82250112091c026837d0352143c057863901964d1c3568595075925be0a5896b0a12150ca02801d1ee208940448349065a40f41be81a906c2144404d838d015e032ca3086cf0dce2264596870b19d235bc16e8beb139925ae0d681ab1fbe3b5c0a583251ee20ffc821805c92470b5c16a81eb12451fae07f87eb22b125a63378cec92cf078c4b1d41f2031257e83b822520a9256e24887e092af294c51c933d0ace0074523495389fa13e43b785190c19253e9f785fa929751644a485fa928f365c3b385f28983497426049438e7e1b3249fc7490f3124ee4e484871395248e1b089228ca708045fe8653246524e687d8a588ca719ac32949378e5e) (ReplayFast.packedGroup 6 0x11ac40388090d7a17f412f834103b208f21d2c02f01020d6417880a505fa00ec2d18aae845f02041ac802f00a2251439486dd1b6a300417e875f155d03ce4bd8a50810300bc71b83c3040200bc0d986d100a2251439486dd01e6338c05286450c022aa419f889f114222649638c73196221cc6638b81176e02040eb822f146215b436687050ede0e9449283c3157a17e21d2c6d1074a1d0c14c87e0845f32c4243857d05ba1e7c55e82990ece17e2079c3c3005e06cc3688051128a1ca411781d301e633a422284750ace179c5284475946207fc51b4445865a0ccc02983b786fe2eac118d34505a903ce11781d3054a0f0c100802f03661b4402889450e5203cc2b384870afa15e44718a510c8a2e04118884515920d041a18b0d1142034437186bd0a4217ea117c3c3040200bc0d986d100a22514394856508ea159c243857d0af2238c528822f19d23504118c6010c8a1b94963889f11421b3435e8c730f3e21cc3d18023100e331c5c08885076a0edc11887a8845f180432282a504020ae415e822f065a05ec3f086e5258e227c45086cd18e621cc3d18b81088a31aa23ac2a50786080401781b30da201444a287290dba15945188a37180215b42b481f10c8a18040ff889f114222646398cb110e61f343ee89690d9a1e8c3f780f319d20ae415e832d02f611140ef8005039230f40e384750cd2154c2fb84b920a111d68d0872100a60d8418844458dba08ac45c927506b903ce01781b3146215a42b68051128a1ca451b86450786180436e81f1114221cc4b486cd0f461e2c4528759113e32c43e38c7303fe08042b284450cd21c841b080f3068208c434c85b9074503ce0ef88852226000407944458bea22e488940bf816e02fc49b402f80a21b7400e8739088a189c0178ce90022320423a8ae908f306249e34475888a014436e801d0e72004423a856508fa4574a0292c325be1a92222c02f19d20b941ac402f88ea014c017801d27120312017c02f00a21b7400e87390c4e026c23a805306d215946408039008e4b0c22280a510ba3d84039835d057511163138c810072014c00e809b0d9e0a940f0941b115619741468709043219a48208819088a190223ac01d00a21b7439c801101121594a45867f00b61974112864112be053420080a500563b7416e8ce887d70b9467443c3949e062451a4359936606244d7405180a21b1a0c4c5710ace026c00e81b280a306241ac8051013615c436e864a80a30d644a2856507d601421acc56517de06241ac8053003a06cc28b85670bfe15944bd8a0b08d2318c1e186451c6d0f0e8a592a4831315940c483c308ea1c7438c83830d0625da23ac565128a0fae0088089291619fc32e82250c824154222915287871b7443183598aca1c7438c83830d0e25da0c4c565031201444a2418980a6293c2ff8a31003a06cc2438d570aca168438c8ce90cd20a6c0c48a8a858f046442982c70bf10bde88e82eb8d1e3072075cc47112231f4447882904aa02841e180eb0fcd0ade50788c5149d08ce70d8de1140d081e4608dc483eb121c7b287e483e7507c16b41f1947628cc51b864b10fe377a0e8c78b0d9906ce0e881b3010e07c4524872318a507c60d989b10eda0fac0d989b103a229145208645010e04540f88871147e0a0c6258a0c83e307445228a410c8a0fac0d989b118e60bc42f589cb03a6032415e41d1836626c471581b313621db40e88053036600ec5068087022a01545248a410e52168c66b8a1f122a28bc1df935683a3283452180870e5206cc4d883071ae20bac2b2879708ea278c0f886c8810f06cc4d88e2b010e28fc0e88a4503e6363450f41f383a229140438a3f14861cd450681f51482124c36484d7166e081a0e8c1f5010e28fc04d8a4103a207ca0fac32d03ea06cc1198087147e06cc4d88aa30ed908ce1ac82331c262252119c1b313620af405882fd132a035c11941f583ea021c51f8a4105ee292404d82b709ba1b2439a8fef14890ade0d9889503660fcc19682f7136202c415b8233132a33dc7cc4233943e29045248087147e08cc5838735148a1a9c3228a0d166e1b941df8e27113d0fce15d82b928760ca406480dc87d706cc4d88a410c3e283217bc0871a8628fa119c09b2272350c6f041f5836638b2043c087143e16d40d989b105fa0bc44ca81a11395021e04389e303663d0a043c0870b6a07d443e89950366308a0fac0871396124c2da81b313620bdc06f8994810f16d404d8a2f128a28340fa8a41145e1afc340808683eb290424985b5122a2b0c52141b38d7e08cc04386dd03ea287c5218489036616d408a847909ae026c1f98a0c836728fc50686bf0466021c0fa8a1f0366149429484891482290c300820111be11a41f58723013634e43358a2f194a2f64324899510ee31cc6588b0b175a07142b944898d7e08cc0438a41148618040fa8a1f0366080446f8a0d077e122451f84690a5214941f58723013619ac652864910ee18346398d4b19621d8458583f5175a071401b857385e624d2244ca4309122d041194489941a1afc11980870dba07d450f86c307d628fc08a84d701360fce517866b107d0fae11986bf15b229040fa8a1f077e021c30081b30a2211a48408ec71396014c14a91ef145e335c7554233948607d40d98915022a026c5248a410466173c52241f59482))) (q (q (ReplayFast.packedGroup 6 0x16fc0dd89168123057c4e68091211d0236249808d03650246249815f042e294404880b7003a36d45078a4d049e293a05bc72909b6409c06f93728123044424986dd0136024426d80b713ca347c06f40b782be2b9a048c15f139a124c518802f175e004419f8d5711c6124c0d98db5011a3fcc48b844b016e0dbc1b5836d103a02441a588dc82bf0a942498011149e06cc6da815f0506026c5268a0f0c0a242424084930ef6355c4718bc9182231a49f68811102a19440e48b2d113e3d7c53e89491296230c0f786bc8507283c526824f14a21ca42f289b319ae30ea127ca31005e2b0a10bcd57139a2934554889f18e6283c5268de9149d057e28e8481141e355c6518a4c82af293c0a7ca0f113a28c2082c9cd13a626244e289c7139e144c34a8d6a810f263c4c889991fae265c28993ec80130144082814f0e6200240e589c48013045404d824f1f6627240048087113a27420a7c10500a21cc402a81cb13a5041608280511546057c551941300a63ecc0a78295022a026c1b486d715460024043867b210e282c1558992829f2a8c5e6412b8ef226aa082cd4300a102760718922810b22ac3f188ad102a147c24e815909ed0146028814f1e4628ac52f8a7511ee28645a8828305860e940438481020a044410b82cd137a00ec30f843514da055c27186a714760214662812b1d32027428d851f0bfa10dc3fc88aa886f29f41328704813b12046328811165a2f743ee8a7d04ca237427b809d069510d61418217059a00ec08283a51432053c5158a5f00a2299c708873514aa24540cf8c9f158628ea10bce3f086a085c53344359432053c5158435147601441d28087090229d4536893114cd10d671f810500a20e940438a19029e297c15986a702ad04ae240884502562132166c10500a20e940438a19029e28ac52f8a7514ce181410b902302ae0b343538a3a842f04141d28a19029e28ac52f80510216295448a8c9f15860acc51d4105829e28ac02883a5010e12045a88a19134210d44eb80bd093e205c5648217054e041221ac2831432053c5158051074a021c2408b5114be29d453386050ff2207441d885312b228ec59a843524be21540f581fb0bf20f3c70a84cf14aa24542b28f4d0b7d10d659a8051074a021c53a8a19029e28ac533828314be18145a884810ff220744ac8a3b11563c8c0e98497122a135c3658aad0416408c74f412b97ba2d1446e812b093d0fae51589151ad50e960a7801082af055c5364283a8c20a0c50c814f1456297c02884e309b628ec9088a67002233e20abca2b122a222c0ab4283874a0a0c4de43a593de0804028814f0022021c5158b5114ea1b24365862b0e6a35a452a4283955a053c51580510022021c2408a5f14ce29d44f78f2311ee29b48118fad115a22ac4578c73102a32c43cf901310e624cc67f421780a2053c7918a2b0022021c2408f44829f0a0c10b814f1b1a29520a7c05114ea085c0a79121226e0bb6282808915b6457433f8dc5044a05343208edd080200aa0a7c5b5029e268402882ed1476134c1d242ed94ce297c50c860500a229d42b884b727f6053c4d081bb086a07ac17683eb180a216221ac2d705a60d8478b43eb94ce297c50c860500a229d42b884b705da2f045778487115e29245d4850525810e9668f8c4e86b32b5c35e946a850727bc0a7945e842f0a0c10b80511d9218ac269854b19b90c3e235804b10150a0e10b80511d92134c2a58d1e842f297c5368a670c020144811821710c6152c9e093fb07620a0c64d421794ce01442da8217048b134c11e862b19b908f62698d1e829f08f40288c810c4e381439c8a5f047a299c0288c810c4e408c2ff8a1914ea1a9c51d824526aa4f040a7885285df39bc54a8565079e368c38342838c860bba11ece3f045f035c44a4217974229b20abca55122a327c65a405180a21ca43638a19003a01443948627137a297c53382fd13423814708405194ce045450c80511f7a00740d98f4d042e28ec2438156842f007408a805103b224545158ab5179e33fa0ecc4d3086e07642138a9301b5076608a801d078e185a0abca551f461b1451d405194da286408a8a55003a06cc47b8a6700a22454515848102ae297c67f8c1120662ccc323883b1225055e5338a19022a2954536801d036601445158481122a3ef450c860b14be33fc5a88c112066205c323887310ae0c3a028c0510103032c58a405189c228645368a670c16045452a801d036628ec80a882117c22cfc41e8d451f7e0ec428884ac805f0144017894503661ca4368808106b203cc0ab889f03b236d471b82f10c8a02943728445042d076601781b30da225140ab889f01020d640ec86e682af00bc4a2808106b2014439480f3050606cc36885651c6e191430c822f0dc6228445288730eb235fc69686690e420d840ab8a310b720e8c0ecc44507d5055e01789450aca02041ac80510e5203cc71b864503661b4411786e3114221cc6bf86690e420d841418435114a1d6444c87cd0afa08f40ec804506860e8c172815719d2468402983150626097c87487b10e0908f6040835900a200bc4a2872901e638dc32281b30da208bc37188a110e6186469684651515076601781b30afa159c02889450e5203cc71b864501020d6430c86d1045e1b8c45088731a5a0a0c21a8d7f18e641741d2844121f6) (ReplayFast.packedGroup 6 0x2360d9851d09021b742498023022a3c8c04d8c73102a2f845dc849d09363da46ce83bf0ca202cc05d879f13ba0a7447440639632008a030c51d0902124c88f8ea7113e31cc40a8be109363da46ce83b907820efc05980bb13561dac50940358046045404d86dd00c6085c0d984810a3a00d404680611331023601a82170366120404680230e6a31b40318091113e31cc40a812b1d82076c75040918366147401181151f76026a01ac21703661474240808d00461cd4636868d00c6045404d85b5118e273c4e28989134a0efc30f80350936205c40a8b3f113e38f488f9007082219448088833101102360318023022a026c24986dd002206cc2ae811309021474030c0bd00c22dc2031c6dd0926008c08a8f2301362c1c39a800d0d4e00440d989210d66147444e893880c32ed47dd4023830e0414031810502be00740d980910046284408389dc8047024423480230122057c00e81b3020a023403084db0a4e1b741ba85c5036204a2083c6d118a20612030c6d10902149c36e810700c20dd46918a11030b284c4698184851f005c00984a082071cfc70e4063801a3ad2011c493030e1b74046815f020a00bc00e81b30da21204048852706ea367c1cb8cb508c236a478f806300c2234c50883db10fe191486a80231142095436641018e52040c0808684830f061c0af808d0e5204145f7867d0e3606b4342828f1b8a196c066828924b50a3e5f78449089e1ca433e871b0bca19047b5823f051d061e0af85e50e52041466b88e0811b02440af801d036604140c3808d25de1b4424085270606227c43f89eb19e62852181c481102a1e7c149824e811b057c0468187020a0e9418144359ae2303c3cb8e06874b25746a4430382be00740d986d1090244040484187811a04140af801d03661b4424080910a4e27044e888c7139e06144e9895d21b22d2a0c2c6d10902149c43f86450c0207fc44f88a121a225540e48cb110e6095414f83b90782001c3a18ef3100a1c142b683f91d350236082815f003a06cc36884810122149c36e802f011a1a340c281871382274446389cf10fe191486a8601113e228444c8e9b17c2088412a84c108721c7c36641878da212042938303113e2264451881517c21f7463e8837093a3eac56f800f09ee16fc78481870f3e3c2c09d8297127d0c0e3688980830b27844e4874503e102360c28111020a057c00e81b30da212040488527074a0c0c048802f02be00740d986d10902149c609833f011a32e444f88991146338440a87dd18fa06d47d584f309ee435c6b980a1087211b478588070f2604ea1d2c9e11ace2722181c9d1118e271480a89171039061608282b0820f263c628899880c7124c36e8062820b04140c2849309ce041a0c2c15f088a04140c28a0b1426044401782c302be00740d986d10902024429384930dba401c670889f113220545f086790fba126c74b856f012a13cc204818701e20c0c3c44185820a00bc0af80910a4e124c21a818524de20745af83a4830b10d4082802f02be02442938493030a003465a883d17c247820c2c5ad030910d60af801d036602442938d6b102a227c43f800d0b5a014c19983a5803a40140d94107820e11140af41858666014a083c0910a4e0414017810702be00740d99007114631f40c28397990a3e320c2c15f003a06cc082802f0122061436884810a4e401c44c87dd09e6228c63e889f102a126c23080a1074e0a0c3fe877c830b057c00e81b3020a00bc2408091020e1b741528ce31e16014c1bf82d501c61b442408527200e338444f8899114631cc40a8be119621f7463e883709362b7ca0b800f09e613dc23080a1074e28d45198c03030a1c441014107859a057a082c15f020e0414166c7290d9104160af8107055600740d984810122149c24982cd072e041460f8bb510b50e5e365815f003a06cc24080910a4e1114803889f102a127405882bd04161fda166c503020f0aac0af83970e52041c9c4815f003a06cc2498105059a5034322924c820f057c1cb8729055600e4361801d03661b4424080910a4e124c36e810706fe0e1495e91af113e228c167881518fa307c24e8ec501621a8c057410782be0b541698107098e07ec8d6802a872f34340af42cd82be00740d986d1090202442938493183e205444f908a8557136c3bb415f8dba124c791809b0122085c0d9815f054a15ac29380b70e16099453e82ab107616fc2dd83970d9a401c3c08282855712042938aec8507120444f8899114620543ee8c7d093a13dc6428e93012e03020afc0910136085c0d986dd09263c8c2938283118e273c4e882cd1292213ca2c85fd013615ac36e84931e460aac0af8675086d0b3644f88151ad62712141c0910a4e026c10b81b30ad6438c36e84931e460a0a155c09b0ad61b742498f2302be1c1a141c56b0902149c7dd833f113e22642258815165a1f741328a7d09e613dc21e87050f2a1ffc09d84a1074e332a09dc09702b204ea127c9dd1ad6279a10bc4930021057e36e84931e46149c04d88ab16be1b9c453823b116231f43f184810ad613cc27b840b02b6085c871815f00a5085e50888e7196a247a0afc6dd09263c8c293809b11562d7c2b586e7065a22c463e88ad102a35ac469892114260cfc64287c9138a263c50582b307e502de29388ad115622c440a8c7d1622)) (q (ReplayFast.packedGroup 6 0x22245af808b13f2221c5ee9459074a292a1d9c5311f8e3f821d2c01d0dfe0dfc16a837501c634dc5064397803a06cc5238b750dfe2d7c976834486eb29a400e8a42868b290400e8a60866f127c98380c086072264596870b0a010a3e48c900b0651093e2a18c0c8407061c4f6820309be13544ee8ce9042e1ee44488b7313cd085e00e8fd52119080e4c58187060227b20dfc5f91ce62af20c3c187037e23820c3c217030e2794004811509ba409436e83ac830f06fc4c5824f13c216d467481bb13d227740c3805513d611a436282030b861adc00e883913e22cb47e14187849e27844f489dd07b206fc01c898b0b6a33a40c388cb13de0fb428b852b0a5a06cc00e89f1199a27ac31389e70c0a348434d82690cee074c1a28c7317c217ac261865101ce24aa127c1870a22085c0df85d0830f093c14789ef042e39644f3818713d50a3e0df898b03760a3c2da8ce913c216fc41e8be11cb90a3e12789ef0b6a085c147802f09a6347c12789ef042e16d4147802f037e0762147c28f13c2085c26981bf049e16d40ec8d1e851f06fc4c581bb049e27bc1f68217096e3f5467085bf003a2e4419f883913e22704596863d22ba2d5a127c5b5042e06fc4c5805515ba33a412786b71faa00744f8909d1f85093e0df898b042e2b744f085b519d201544f589e903762bdc4ee421793be00444f1802300123354105c02313de01544f5800913ca06fc4c589dd0d2a093a101c9e519d227847ea86c4837f06fc10b89c0837f06fc44b81bf13ce035c101820b0bfe138431389eb17f212c42888701076227bc1f68954842f080c10581bf2196189c4f389eb13ba27a405d89e5030e27bc3918add13e234e44f0420b990206fa101ce05037f277c01189ef001201544f289eb13ce06fc36484db13ba33a44f090a713d106fe4ef802313de1c8c0df89dc83c31a242d341bf93e2277c01189ef00aa27ac00489e513d200444f18cd5165237f20c3c9dd0046277c36e868d13d20eb400e89e30a2e21fc44f88a317c231f480a8d2313c202044c541859ed62be20afc383070200ac341865915f2113c320831b0de904ae3ca813a821726c400e89be82131b8c37389490476105448f41079cd62872082c6bd068217ea06ec5230a422ec433588ad115622bc6588b5f0f9e1f8c4398dbd1e523cb42fd87f30f5e0d6c39784fd054609741fc86e108621a4205ec46919a502ee030800881230454527801d1486289404885130786367a048ca250046299c046c72319ad01c67ae84af00e212c203cc02b0b5e132c0848f63095e12c46c3806a80e3109c2af817315d501860388eff00e2045404d806109ba01e40d9808d00a64cfc0f088ab003628d408b854a811b018403c81b300e223ac52c833f022a026c26e86cf0dba0c1c046902514c6152c3228aa91eb61acc44f8899037a121c5f087e9165a1f741b0836d0e0e0b54049867101c61dcc21b84c507561d0a046d07f00e3018426e8117011a432c03081150136023472480530dba152c35984dd054a024403885650176248403c84af07b206cc34f83610c6e2e62038c11500c2137404d808d1c92014c2a580910dba1acc5a68071124218ac0d9833707b24b8c05d855d124e12b41d88db91dd23b92048c09b0dba1acc0a68337012102ee28891430a723eec7b881bf113102463678131029a02ac0d984af090e14446788fba811b018426e9025022a026c36e89210a961acc1ec82dd075a1b2c2ff80790366121c0468d79003502360d988ad17c2256203cc53927823304282930080c3045404d8023144a004436786dd144608d40309497021626441008735022a026c161902709ae282450e8b37167618141d08c9307b22f046958c9504c6073455e40618046386201ad0271c31008e0118493006a018403c84e3001a1a9c36580c9002218ac15e808d041607ca03cc0610dba124c01181151e46026c00889210366120428e8079103a02442ff86cb09ae0cdc35991e1097a43ec90440918046045404d80610dba24842ae8493002206cc05e80791156214c28e84811e46041444f8815051e2dc404883bb093602ec0598a5b14b20ecc06e8f5f14fa080a082c493002206cc03c8853006a120401181150136018436e8921200e0cb415d8bbd25fa296416b94c7184902f605e8023022a018436e83ad092600440d9851d0902026c490855d1e46227c44c88150f3e1f741478b7101220eec24d829b053e0a7405d8a5b14b2246c30580dd8502193205ec023022a026c03086dd092600440d98481006a14747918aed11560eb4803832d057602c406e92fd16e220443f0829b00a60c941b0801b0c96135c03140918dba2b14490408d8046045403086dd0c9606cc28e802309c600d4365811500c21b742498f23013615ec653808d115602f400d90fb06d62772046c51d09262d7c3f190071eaa0cb409883f3057201ac1928211177d01e601a8b3316be2f2a031c4cd0e56132a030c061004600d439a8b0718da124c03181fd17ea0b5a031c0230e6a2c1c63688e080c3008c39a8dad00f201f401180350e6a2c1c636849300c601845fa896480c3008c39a8b070926004408a81b318da026c0308023022a00d439a8c6d00e2124c00881b3160e1b74791809b011a227c4569007065a024405ecf57277502462408bbd0902234c50985911415) (ReplayFast.packedGroup 6 0x2744b044498daa373c0f0c66b0ce23a2c4758a591426146428a84691b7220845f08873107a0782131c6bf03661b5402a86dd001213bc76d89d3142a3e345318d21089228dc13a8a01090e34ac17e881d04c6095c1d08abc88930f3c9048f67146d0eee288838b8e463b1a0e7c053140506ce04d8a72827b11f40d98a470776287c09e8a4109c60af209ec1b307160eec50f81cf149204f435b80b1089208cc2ab873b0cb22f1c288849d1666222422f44498366291c89681b3148e04f452183bb143e073c5248449148a02c435b86092056354452043bb8366291c24c81b3148e0eec0e78a491aca15547bd91d908e90eee0d98a47077628bc8ee8496877706cc52383bb0933035c24b43bb871628fc0d98a47039e292409e84b3076212645e38233239e283452283bb17c62c7c5214499948206cc523864309320eec5f18ad08933073c32c8a4887db17f4618413d8366291c1f681b3148e04f424b44419a1637ec2fd413d893229041c5844113f204f437f81b3069a466415d8f810162287c2ad873b232e144425e88891666354425144bd836612f45234441827a06cc52382e90602278c220899488bf06cc2608a46888306cc5238a41097a06cc523838b0dfe223c4438aef165a09fc2b2894501fe341426781eb141a0f3c52188930bf110467bd919915f904f652081b3148e125c22f8a1f0366291c09e84410d8222245c68c1d141904f60d98a47082204f224ac60d11d21e0419b413d88be06cc5238a1f0d82223c5778889166613f452582e905fe278c4d88a43027a12546a8849a892b2cdc68280ff03d607ec8e68445952e133a09eca4b0366291c22289cb071604f4524845f147e287c36088890f9e2e34443864311be14442948bc70fb627e452289050f26130c24a87630ed217b2261c7f90f4a130a27ec1b3148e117c50f844513960cb415c84e383a6013c50644c38772171a22fc4990366291c52584451396473c5f182ff060226c44ca845f15ea0eea22fca8901ae074c0f185ed1aca30fa0afc67d0e4a057c38d43bb8366291c5228f4f14190e9619c890a87170e940d98a4707160eec4f18fe3092d0ece22f866d0d210e9652084451396073c52484c3080a3dec0d98a47074a19ec1d986150c8e0f04360902b111202c45c68b030bdd130e22289cb039e29240d98a47074a28bc1d9868d17c61b044448b3309860bfc18089b1132a138c32f84d59ef62d0a261c1b3148e0e9451783b30d1a2f8c3608887165a22245998a41039e292422289cb09aa19ec2da82ff1362130c4fc84e3205a292c1198a0d1f963cd46ba83bf0d7a2534983882e89c714446af8c6106a602c48ec44cd911e2bbc26644d589aa073c52487271496130c7c444d586c20e2c2618f890e3a292a1d9c1cf14920ecc52243a5874a287a266c66b16f513161ec84b98d7a232441243b3888a13121c5c1cf07150e5e3328eae871706cc523838b14920bd426241338e5a04ca1c5c4b9099a292c78881b3148e29141c58a430c1213542e685c90e4e29241cb89f91dba29041d980ab095e287a26acf8b149513360d98a471486159452286ff19d6130c11943a5888a0e944e544c7a68a0caa262d0e113950e2e0d98a4700520e2c89681b3148e42b47359428871706cc52384c507160e14896438b898a09cc03e81ad0366291c2d984cd098e0e2a266c1b3148e13141bd912c898f341424b44c59e2232f4261c1b3148e073c17f82f5060229244d889cb132a0d3415c81e31abe2d0a260ca41097b311c52144b98776278a24cc1cf1491118e13b83f3835a115c01543f18c9e17f20e7c47d027a073c50f83a58366291c17f830113620b244ca42ad9e6a1af43ec41cf8dba073c07a89f9092604f423e82a50366291c46f82ff060226541f98a2f166e290450683bf0c36253498386c10a5e22244438b8d0f4a24d20e7ca410366291c24b81b3148e44b4088813d055a080424985b50366291c46f8f3d145e2cdc1d98a0d077e186c360894d260e222444788870a5e2d7c59f8bdd074a292ca2c85fd039d0ab60d98475148d08762938d6107e104f652084410366291c51f84b9143e1b7448a847d11be1b04444888711222e345998b5f17ba31f4174830116da3e144f1899513f20ab4322864f148a04f4373913906fe087473582d50aca3bec517413d865a0d0c1cf849900960efc405813c855b1b044448b5f16662e341568c5f08c60cb40e988688933126c25180b11606126225cc1b3148e44b423e81b3148e283436e8a4116e6186c444888f16be2bbc5218301132a035c7c08a89065a092c0e987530762474c2598a2f0a22453c1ec86e70bf2341c89c449786022652244cbc3121511f60d983ed148d11d617f89b088cb3c4439e44498e4a2b8c0d98a470e4a05e400c8797145e25d438b8449088a272c8e78a1f22fe14445208301132a1bc435585ff1aa22532222c1b305ea291a00cc01915f225d2220c1b3148e10463018a4287e706cc52382ff05d226c479e89e2877706cc56a43b38366291c3228615145e1b044448b5f011627e459983b30cf6010446f83bb0bf60fcc196833f139610446308c7918bd10460d98a470d82221c5ee8b2d0dbe0e9452590211aea090435e43f38366291c360888916be022c4fc888717ba124c3748dab074a38d21f6c2f513950eee0d98a470d82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x381483b8c6e807f04f40b480510da200fc2d6837f01760b5407180e5022a4b4c9a2941f005a4bf4017832b175600e43dd807f065a1c6c11884b3095e0ec4361821903a605b428b8bbb11b2293c32286011c6505b6368816c84630cb409e86d10a2205b6373889f11462f8463e8def166105a601f80e5024b1c8c09640bb807e0dfc15982d2813b05fc1af407189c223c201fc03f00a20154004813d01361b54072807109a613844a2812d013a14443778d65044a46241948361026248b445588b10fc631f427b848716610276072803f00a202748b286fb019e189204ec0e500e2134c01f805100120f9409686c309c200e42d4809b22ea027480c80e31daa00b497e80bb1dba00ac259866907fa108422c409d814e01543c8816880e3039403886cb0bfe00fc0288add001216a409e809b0daa02740b684af019604920b6c555078e188a092c0e50d9617fc56e80a700aa12bc25680cf25fa459416a82d706c20c6c0f5922d0bc222b44588669196231f42fa904f1d8901c601f805101ca029c02a862b1902261a01fc03f0dba04f404d86d501ca01c472788630e72145c702855d0376049435985bf107a20e45f08b2d11ba22ec916412581ca00fc36e824500e300fc36e80e502da0a3c05a80711e4a108458085a907ca04941188324824b0df41bd83d080e30a3c072816d0dba00fc092903b095a01c406d8423083a0df41bd85a907ca0f42092c6dd007e05b414780b501ca049426984e10b520f9401c845f096624647ae8edd06520df4015863f0c76112222fc0e509c2134c02d8423083a129c22f80af20320b54636862712e20c84350864088bf3b540168edd07a319fc22c802a851f03940b686dd007e026c09e86d507a200bc1e388d109c200e414784b30a22157c0b9817f015e0c9407183611b621c2c19f8a30851f039406792fd00ba4064112828d0c4e0a3c10c43d196020392092c16d01ca1b7401f809b027a1b54321865b1b8a049444c8b2d07a20c2c30b43d1813600bc385814106c218d4195416d81ca00fc0399389162a0aec2d483e520ee0f44016816d0cfe0ff4224c47108b10f4616a83bb863a02ba19fc8ad11622f8463e800f16610ad644f88a317c231f446e8b30824b3684372833f139902ee09e86d51cca25848c0403f81ca02ec36e813d1b1a296c52c809b007e152c44e86b281771b7409282b50776026c2da813d0daa02ec1e8811313a2269449d89c90e6a181c0f7857b160e27144c4892907b2348441083a1167e17621e8c6dd27120eee07284dd204a0eea15ac0e509ba1b7434682b5077702ec089863d0717450c4bf42b58d1a039426e8502824b03946c6854b01cb0ad409280e5059f01440119318856b03944b14125824a1b74004805501ca004409e82b506c20dfc04d894504923ec46d842b585a60394159c1fd04fb089c26382d4849328dc5188a33143a0b7c4768a0a83c3389451341578c6a0504194412581a603963c880e50dba01540538009067a3b1c0ab86c3024a2f6401c816922ca1bec02b824912e105a61a7904712e1049607286dd00120cf41c58011128a3b1c0ab86c303c2026c05380550f22139c1598125235e0b3c8c4829112e1055e07286dd00120cf41c581e10022026c0538055027a1b2c2ff827d128a0acc071816902ae29420b4c6dd0012015409e85131b3e0ad41b082d303d60eec0b48a368777144c36a8e630cd6258450542b58a261b549168db110c90ace09e86d505ae0b540f58361245a22b440a8be124de0a2c289854f17b6367a13ed2d326924b620f0ca2501ca1b7400480a7138e0154513833d002204f404d86d51cb619ac7638707115a32c40f086cb144617fc504892326aa287407f8bcc83c31b740048e5b00aa289c512866b027a1b5438388b118fa288436181e117b20b44613899083c31b740048e5b00aa289c512866b027a1b5438388ad17c2098a072c051004603942e78a210022245451188d7027a1b442d68a250136396c0f0884f0dce3e141a185fd041a22b44588be118fa16fc0dd89910566098e59b9310841b3d7c21b41e1913e22644518be1165a31f438585bf06c206ec16a899101c6237408340e580a2008c07281150469039602880231446289c3228011027a1b4448a86e3113e2f84658823500a2008c5118a250c020dfc16a80e3144a34c40f58a210f22004409e85f50cd246843cb800f143903564738601176d0276288809d0c861bec196841705861afc1dd81b30daa015436e800909de029c580894504c6039433586710ce63ac47458a59142628d417885190c92121c0f089b71cea0f4453e80d51159039620b86d50e0e22b465882b70a32039450888d3138a282c5098905090e36f43cf87e905321cba072c6d50e0e22b465882b7115e21cc5f082c3092611a434b80e513a228d423b827d090e331478980d481cb1c1c457887308d21a5c98d88ad19621f0c30989c911b628cc42b827d0bf618c46c487a70f0607e4000829703ae0bcc061c0c30569027616183bb0d7e06cc36a80550dba002427780a71602098c4a2809d1462282c6808a34813b1b542438449013a19ac33886731d623a2c4758a1305e2146428a83d1136e035441e8871079503564758be10fd212fc07180e505ae266c64084e1041a035204ec6d50e0e22b44578cb110e61a4415b84691426) (ReplayFast.packedGroup 6 0x1cc06d40798aa60142038c62b16b9018608a800b17de1ca433e810121521c6c269879704e209ac2f0820710c100fe2de85bf08d221e2005c0610012008c6a18115001600fc2e78234807f01840048023001626b401f82e5030d018603080510046002c512807f065a01ec005806100a2008c03c807112ba289c5108011027a288c68c81fe80ff01ec005806100a2008c03c807112ba289c5108011027a1b4448a803f0dce22844398a2514461914300866309b628246268669158211cc094407b801601840288023007e03e40c3407180c20144011800b007e061c07c800b00222cdc09e8061122a01443688071065a1b9c44f8be1004600bc988407180160184028802300222cdc5108915005e00fc0c38a1d191601c203cc06100a2008c0058011027a1b4448a803f030e026c72d8be711562d7c3738c13065a271c17380719d1a2642030c00b00e2018404d8079014e015401f8ae9007e061c16e8803298101863918e3b00c23b4438e4079814e002c008813d007e2ba428994c080e3029c0058011007e01c4574813d030e144c07c407180e2002c00880a700aa04f401f8079067a3b1c391809b0daa3f0c008803f030e22b4458881518fa078416e8b89139901e6053803f030e02a43334071801600442b28945103e1c8c38e80618d0e01e2026cad302ae2ac2005c07b001619a402680bb028202ac0a681470c761eec191807100fe0d1c8a18d9900c101fe288832d0136251403f85550896014203fd1750abd01c600580bb028e1eec33f803f030e01c403f80a70b2901fe03880bb015612bc01c807b029a002c0a387bb09ba251425983b1027a026c36a804d0c760c8c01f867f0cd2061c6f1807f025a1b0c5a780e904d222b432993e32466352c4d989af1a8a26aa03fc09b06d601fa05dc00b009a336a054c2dd030d02265198fbf142101ee005804d00f6050466d407b8016013403d805d01ca02ac66d407b809a089403d80bb1a6501ee0268f71009a37041a78349044a016c0058125028e157c3dd8060801701340b6832500f604344bf84ad078e02d4026803f00f601c4054810d0ba20f9425792fd019e12b41e3842102da18fc0448227068e3f242d481c308b206bc005410d809a01ec038816d064a02a401f8e510c7e022409e8227030e134c26e8039021a01540538fc9208e07a404d850b0daa084c7e192331dc222b445882930f3e31f4574848712f10436026816d021a093c057410d89ba134c028802f009a02a4044813d007e01ec03880e3021a06ac390809b00a21b4401f818708a22204518833f17cd01ee026816d064a0cb40548089027a089c112851102fe35948a1805d00a21b4403d800b02d202bc07280e321f21eb4017872101360ad4373428f890e51d425f4169815201341128d6502da093a03dc04d015208946b2816d064a05fc02e803f00f605a4127c0730d3d05a60b480ae82db02a401f804d1ca218fc044813d044e08940c3814101560c7c0a3805d057600ac07281e9049e35948a184270846014401784b10da2138401c83e502d9093e026803f015602a4112814100ba039418f82bb03d2089c0a3802b1ca218fc31a8089027a061c03884af0df612cc26e8051084200bc01c83e50da205b622c85a90e361ca414882131c8a3b8424388231cb9022611382250112522c8ae802b089e395a054c04d015204960a6832a8153013405480bb81560caa054c24d015210ac20e8640815301341268327009a01746cc9189049a157c08a8060809b00fc0268321034a05340558141017609340b681251562155405482ca82db013419080ab007e069405d824d028205340b680a9022a157c1fe91550c8109362f084b282db00fc0268321029a02ac0a081a5017605b4028831d030e01e404d82310c82190c8aa805d049a0afc03081131c9e23e20b6cdc50c8205b4118c40320921074259416d8152113c57f407f8136044c3258293210d01e61c183810015013603f804d027a00fc0b6863f065208c40288079016a04541c18403089e2fbc1474231807e04b4377824e82db01fc026813d007e08c408a8383024a01440b68729051f0a3c288851700e21e6a147c187051e032c85d428f827a01443688115030e02bc58a8ce3021a138481d83b105ba27442e989ce82db08c41c1816d00fe00fc71d824f051e02bc702810c851f129c364424f80e20ac2118c16d007e02a403c845d1aca08c401581a92516033c558916506361902118c27100d62b4c3204079807e02a403f804d06c201440308231049e134c1c68078849f04f404d86d5005e1e6c1818517182642f2118c03f019601c4057898303520274587406180c201420b6c07f009a0d8401f86690c7602ec194838303524a2c345832d0136032c02a80511b1a04f43cd85170eb505a6072810d09c23bac03840e589a6347203fc03f00e602bc0d4807f0176039418d82ba81cb0ca4320915520ed02ee3dd8ff680ff18fc1949077083a106c259404d807e00740448391009a09c4194907707fe44f2026c24f00a2022400e8361007e02a41c88ff7009a1424038807f00c313740308117022501fe044803f0ba216aa026c01d0136093c02886cf0a2214e48ae806b065a01343738941113213fc596870b005e134c9ea403f81ca00fc00e85050a8614e42a0915d05da053411287390652)) (q (ReplayFast.packedGroup 6 0x26c004802f025222ac5af8b6d0a220482094c00b04fe014a076c03b27122382068c0ed09a60342076c07309624a1c25740d18e52007409e803b00a2002401780e90a2e002c02986d3257a0ccc4518ce118fa06ec01f8f8c81074af444f88a317c231f401f8b3114c6354c50a403b8012002c04180d10b46320427080d71c0a1c8c01d8211058248d475940d18016014c041801d027a1b64074800902520154391800d19ae420459b85111cfe03442b281891c6e168450583bf1ba21be2068c08302521c8c84085110d8e17fc0048cd7003a2cdc02a8c53001a002c029813d0db203a40488249190e234c508814f1a520f741ed80d1025e3f243dd92ff030e3fe414d8853051e17746c440d191a61c8c0058053003a04f436c85a10e32061c7fc87bb0536214c0c1828f01a203b44a3412f959e06b438b812f0055053e00480830e4601546298cd7001a002c3348aa118c63db44bb812f889e104402d865f203d04a60058053003a04f436c80e90012014448a8023144a235c504833316da227c4508899114631cc5f088730f9a31f480a8a1d17b201fc2ff8627001a0b445118b81258e3d2c3228955188a19a43368c4b076a045c2e085650ada1c84382884706c21ec409a822d1035045e0dc896a8107002c029809b0dae002407481291a9a04f42b5812f030e244445688ab115e2f8465887e310e6053c02a800d02da05a45ec85ff0452123424784811fd63fa47f888d705a219ac0688d971a424c6c6bd8747000e020c08b416d9c0a1c049e14169827a2cdc0b4414f81d2026c6a6813d0ad600240288d1f0046136c2708262825f03a404d8d4d027a15ac004800b00a621f40978b3702d201540a7805082d30024074809b0ad6002c02986d7001a3e6c12488ad17c24c44937851318fe367a094d3890251053e48a90e28253053c005805301361b5c004812900a200bc48888ab16be225c008891516d904a60058b7f029e014c04d86d7001203a402a81a1001a48b400888b1027a251463e81290a2618420a7cbd900f618aa094c6571449045e4a9851509f103be2e185bf0a264f62074c00901de26cc17e80e881df002410080ef022e026c0928a210046014402a8a510016014c36b8a4d11c6293c0088e8b027a34ec24088ad115e31cc40a8cb10f3e21cc5e48bad0546241a092c00915ba08f208bc01d027a03bc0748009024a2b7408b84811441049600480ef01d20444028802303b2288208bca4d02222b743918a210d8e283c52785ff022e1d046088cd915e1045e5078add14421c8c0058053003a04f436c86430de614446868b9f0415040613f8065115503be0048a4d020201540288023005e002c02983330da6189c5188a4f11c61b1c3948a0f01360f641b481bd04fe438c03a864f0ca222b4455853317c21f3c0ae80ef182d04060048a31149e03a4088800b00a62944080801d027a1b64243811700a21c8c36386c9141e139c2ff83d9024a0c642a88fed19290496391818c822f28c40058053005e283c60b881d16be04369768a4c8203002c029809b0dae002408b40e98012043408080550016014c52780e901361b5c08bc3691d1648b44568cb1056d0436086810100aa00244cb800b00a62b7466b801114421c8c09e8233013612047458d3b115a1e7c14d831910fa061a086c009136604347114115801630ca086c1010012265c527810d0e46335c074410d801204340808011027a293c4d980551f1a026c751814e821b00244cb81a1021904060808009132e01440118a2102ca3e340048023144229343228a4f0016014c976889f18e6331c1d884e120750406004899700a2008c5108101021b0024718410180120682074c009132e01543918f8d01d220744298e0505163fb415b40e98e4600245188b8d16663814510877b149a331c7068c6481cb002471887751dc6002c029801d027a1b642b380e501d20f640808f8d1312015465c80508203007409e81bb00ce014402a937e81d3159c00580530db228544e2898f00aa0cbc0dd91b100a1039600e813d0ace002c02986d901ca01441998517190e2b844c740e58d1a2ff400e813d0e4652243468567090e40542348c8710421b14288887303761bcc321891c81bf01ec00489870ebe037a06ec03b001203740ba8b5b0e46076206ec00901be029c16740db8012002c61540a78e46343203fc023001226b4172818701be4aa203dc05500a2008c01d800900f626b417882e5138e061c0cf92a880f701fc9c48b5b0e52002403d407f8012002c0298b5b0e520312004c1150136002c02980a706d201fc0048023022a026c0088a25027a036c26b8a1d0176282206dc00900461b7408a9025046901fe0538009004626b403f92a90d4e1cd4583407f814e002401189ad11ae002c02986d3022a026c50e82fd13224b8c58385ff0e6a289c0088a25027a2cec59b807e814f137408b80a681770f6403a40a7814e002436e81150a96192a053c4dd0016217c00580530012045404d813d01030da400d88ab16be22b45f086dd124201d44ac920925da296203fc66b01ba4da203dc00b00a6238444b80c480f30b0c03082c300f628dc08a8a311416182c46d800b00a6007409e86d914664f1c702872300a230040f8864512aa22848e38079077a21cc09b81350cda211c625407b89a602042e88b150956) (ReplayFast.packedGroup 6 0x399c4e3806713a10026004800b011a00b400682b0801300240068187005a008c028400b8016014c0048011027a1b640068187005a4364074809b0ad62444456879f05ba3e52011c02301f1002625b800d030e00d4004803f00f2018456e824480c3002c029800d030e00fc25b807900c100fe01689d1005f02a4006c00d005e00b406f402f801a0aac017802300a200342498035001200fc391807a805f00bc01689d1209e0aac006402f806a00b47b9807f00e200b4032802f138d019600682ab15ba0762017c0e9005e11a4006807f05560074004800b00a62644040872300a22454032883b1a110206006807f0556002403d407f80e2003401680350016014c04d81250dae289c4e3866b05e6264426d82ef144501c601680090016014c03880c4805f003401a802d01d2002400580531412134c01780510da64d6c03f8d1f138a28544698a11003a04f414a806515524b1c0ff86450a2e107c429886f1132075c0ee8ef30ede1f343a387b280ff00b4017800b00a200d4004922500e30374006402f801a2b7403880a7001b00240058053005e01fc14a8011166e003450e8df7141228940058053002204f436c83d9192900360178011027a03a4289803501020034004800b00a6020c1e180910136363c6694083805e004409e80e90a26002c02986d9166e01fc14a808314164fb45194083804601440178011027a03a428980350102003400580530db22cdc03f8295005a1afc0c4843b20ae020c0d987230d8e036c2ff88d30c862844481879d10762b2412a8df321ae1c443a640838876144c36c827f18fe0f12040c07f212a01fc01780e903122f34017807f0016014c008813d0db22cdc14a80e90012144c857808680ff00b401789c700fe03a400e813d139200d44e989d10876271203fc009005a029401789c70016014c04d827f115a2f8475489d0805f00d401680e9001201fc01789c913a602944e2860b08d2019c04d8eb10c260e6a033c0e9005a00d44e9846913920024052801d027a24ec09086c500a206ec391819880ab0f642438c94805f00d47d0800b00a60a5403f803501d200240338e05190217fc017809b0e723bf409e8bb304fe22b44578c7317c232c443980d500aa40549a6908680ab19ac5058a331d222c246bd8137026a169a017c05500ce32042ff8e0500fe0b0c01680e90012002c029801d027a1c8c36c8051005e145c0328d15107621bc44f808918e6087c5db864512aa282c62583b3077a11a408b85c080cf002c029807f01d2019c00e813d212a3b0424386d9202a1ee46aa406780fe015401a802d01d2002c029809b00ce1b5c041813d0a863b040c780808107002c029809b0dae00d4074856b01023b0203fc035005a298c4e8904f006a03a4004800b00a6381447583c3146a284c52c846900fe026c39c836904fe334c77e88af116204f44398c7d00ea145428c868907aa169a03fc00b00a6007409e87231e06014202ac02d00aa3814038801d027a1c8c9be8051001200bc0168035001a391407485170016014c5b6889f0db2121c643807f052a1e7a03fc02d138901c6005805300c3002401680c480ab00b44c3403580aa00d4030807102ca019e004809b005a002c028935b00a61b4c0748d1f09a600bc03f88c713a226244e289c912e60da40dd8be507b222ac45880670d76122c6978b5f0f9e31f40738f31023e0c4c736894e80ff002c080805280e30024030802d0229018601a8729059a134c2708c6d005a039201ac05500a2008c01680e90012002c02986bf138e004448a813d197606cc5e6800b00a601540288065103a0044011803509b62cdc6fb9310806b1ca402a8051004600d201fc125007d00ee00e813c805b002c0298061030e0a6c0168011027a1b6401d800905ce021c09e40618016014c0168011027a1b6401d80e9001201c402a8051122a008c030899100fe0ccc0dd85e519c215ac04d40718016014c0168011027a1b6401d80e9001200fc038807b0e46014401192bd1322289c9ec8f9c80f71b2468684e680e314441308914807f004409e80e90012002c029809b007e15ac36c85131322289c1b481bb16fa03ba01fc0e9002204f404d856b0012002c02986d900e23e6c45688b1102a31f401f8c2c80e3289c9ec8cd280c30024011800b00a62db44518c7d01d226440dd802f0b7d00b60308055005a2b74038402d8016014c030818d0e46026c36b8055007603a400480831f3622c463e8d9101d20184076803b00aa0634391807b0016014c04d86d701063e6c4568be101a222c463e80390cd602049a68a1117b642dc491803f03d61444169897f20b201cc0168e5f224e1b0c136824c81a30634391809b00aa2a9c3198274810715945d992c300e63f62040c66b1f3622b4458861318fa25e203dc00b00a6026c36b80e90012061c5bf8ae5245a22b44588c7d1d6a172c335807b0b3225e203dc47901d10186068807b00760204041812927120182094c08300a2007409e87750d923174004802f270604860748517190e019c0dd8f8c81070144074801d027a145c004802f0016014c36985e501050206028800901a200bc03d800b00a61b4c01d80e9013603b463685950c963e6c4908187010222c409e8c7d0c6633346c840d196b601ee00480d10e720484092807a8243002c029805101a2))) (q (q (ReplayFast.packedGroup 6 0x297449e867d014e15948d0831701570024373889f102a02ac04140a7801219f40088435003a021c0488a71127a299452e8077040200fc09e868d00fa1c848d08ecb13da020c50b80a70dce227c40a80ab9ad600b451440a780120a94529832d06860d047c08a29014e193c80b40a7801223cc306842f14a628a4240808907da16f4110883c811318149f68b69053a230a03ec01d027a1e5c05382271fea0cb432081310dce0fdc60384f880ef0044048867d003a01dc03e80c70112089c191864108063fd402d80b50156079415e40898012031c043807b1cd6081400480c70cfa0244390856500f60344735803f285229c45018089133d034600e813d010e02440688e310a2e38fa068c009010e024400e89150a2201dc0088073096618b4111407b950a01ea063c00900ee01f4008867d003a0e0413592710806106431686ae80f70024986407780ee0f8c00480110cfa1134223862d0c821abc11f8a8080ef002433e8797010e01dc8d084c9099e4bf48bb88951dc213b416e820280ef19f43cb872100f601dc1c4407b899e03fca14807a818b0024316407b801250844dd402396be007409e935b164627ec1d489cc802303143218091010e007409e801100f6031c0749273018e03a40688517113e323c5c38301004503a6004803f14e2280c49e899f12ae02261998ae080f7002400e813d010e024432180c500220224161803f022201ec4798a5314e2280c532893d1472255c0688333090e46a4670889f11321e7c3d2881d036a0a8c6db8def01cf03c41ed87490f1901ee03d80d1113e037e5c386c1108629645b98a1280f7297c51d8fa314ce311c243807a8113037c06d8a051476121c04440df801200fc538893d1472124424390d081bb474c10d85e0818f00241024023988e266a008c0090cfa021c0488dc5018a004400e80dd0b4a1c8492d92d30616132c06380af02e205cc259891509da466403c82f50045031e00480cf018e13b2008d107027e02bc06380cd0021037600486350cba3714048867d005603745389325001229c41c292d304ce079406f82f881bb00ac0628dc5010e0374072c38508dd037e06682bf02e202ba06ec0090c86037450189ed00ca471c17380cd026240044cf40dd803a04f432180db81a2035644f8b87017103460458da113f50316004865b1b8a18d40ab8141065641dc1bf816281730ba44f38c4713d102a652a8a3b14323ea43dc889116e6297a053c7970e2a369204dcacf2335024632c8c550e4a2e4c048865902be19f400e817f06ae091c12181851816457a048c6590e4a057c33e91e90dea42047bd871b083a407a046c61b207d00b601691dc811300fc53389ef0d3a297a043c67d010e1cb438d40878012021c09989e905d22992043c67d0e5a04cc7448ecb0316344c004801d027a020c0888163010e27bc4f688cb10862a143608889122e0b244ef408785d2002400e813d007e124451c8a1714ba121c1ec86050fca0b1a041c00925f5020600e813d1802121c96b8517149e305c507407fa2ee133a03cc0090cfa007409e8d0d0e4a00fc538893d017246847388a0314520ccc3738481113e2054036849a80c3007409e803f145624547aa403f807e44e407a80610f760e0c0a38cda80cf00243754061801201840338565007e04f43688a5f14e203d489c86b71fea1e5c51d8a67188e221c5ee84bf00f2038c2b089ee80f3002409e86d1147629c435b84bf18ea038c4d080af01924baa030c00900ce159401f813d0da2297c0308a7101ea44e435b81310156299c30180790b4a1e5c2c982270c820fdc11889150d82475427a4079801200fc09e86d114e2297c5338067147601e42b286b7084a12fa03cc00900ce069c2b2803f027a1b4453880f522721adc03c85ab07de1294360807b910e2f7496b4079801202ac01f80f501c604f4368806700c229c4227864106420c7c16a89ef05c60aec4eb4067801200fc07a9139027a1b448d0880e80c300fc07a913900ce01841bf827d00e3002438d84650e41019e004865b1b8a00fc09e86d114be29c407a913900c20b0c1bf91a11c7224b45338071006a4244623888705aa2f74071806680e3002453882f920ee2eac0b782ba80cf003c51d4061801200fc09e86d1101d00fe00e870f029a00fc0304053835a06a42878c19015d00fe004801d0e1e00fc194822514ee4a7c496915d0a220c9403586b70d9e06cc3178a2d14c21a3461086c11a7e222444883bf07822ccc5af8c7d093a3e1405880af035200ac21784012572312201fc01d00c21b3c0d9932b0012007403086cf0366014c387834920ee0ffc18082e91cae268c4f8929f0846507c01f862e80a718e402940658012058a029c50f0012007438780650cd2159422b8e570a224a7c8ae846306560c94113832d1c3e376c3d680af00a61b3c8298ddc80cb3dc413b83f30a1d018600e870f029a002453883011342014c057941f2649014e0048a7100a20324939405180124f2a01fc00922724d1c057873702fa37143554035844e0dec133402f80124a32016d1d3084e3e0454491db20ee4542011c37f13ae2f7c44f8b87138a2dcc4e740118246003600493e6801718145e04009805e00b44e7802d0012272401a89d301d22714005809b1a722742005c02d006a274c07489c508d200244e4801d027a) (ReplayFast.packedGroup 6 0x305c1b086b712762ea4799417383d6499c4e2860f07b20b820b6c50f027905a630781ed07b2221c5ee8ab31d9a19d433b81d080a305a4032805100223c448d089c313a627147a7888916be4bb44e74169a4ce05b40b488ad170e09e20b6c3011312019456687ba82d319a40328ded0602262479e89c9007e4cac38487071a76412c1b08565138604f47fd867f0225059636b870a82c700fc5368d0301990026004895682c300244ad415f80121faa0abc0090c5d053e0048490807b002401e4147801211520a0c0091d0904fe0048dda80db0024036413580121f5a099c0090db504be004930a8253002474a412580123242090c0092779047e00493dc822f00246544115801248da084c00924c503e600489ba81eb002452940ef801223ca076c0090e7503a600489ec81bb002453540d580121cda066c00914e102de004873c816b002450b40ab801213aa054c0091471028600484e8813b00242764099801228a204ac00913a90246004899e810f00245324053801218a2017c00914b9008e0048a7a803b002401f801114a629c4514801d004606cc2b5813d0aee15d42b28527005e227c44c88150f9a014c5018e8506d20ccc04380950262024204ac00914060c4c18a86bb05460a8412f849b007a0ee452e40918a1e14241ff90c500ba0334137917725a6020a043c00914e2280c199801103660da4529856b027a159401f92630262058ca54850e80a7021c45a814d157e22d40a690c5013a014a043c8b5218a053428783ff290641dc029cb6b00d6014c015402f8012294c00881b30ad604f42b2801d14e228a429388f3007e2db437381cf068222d48628a5d109e209c129865500563fec0a58052804700245148527002206cc87181cf00462f9c38589ed06c200bc0408087080a024419694651cd604f4899848100ed0246004852719c206ec735899e810f0024385807911e617ec1a0839919c100be0048cab14c9008e0048a290a4e22ac4588b5f18fa1b9c1cf85be803b00245298a711452149c00881b311e600fc3468a3912ae11fc03c90e3039e007409e802f0682008c20285fb14ca324c04088ad11561f2440a8b5f02123eaa040cdbb04ca1af2017c47f0a4e1b9c670889f113206ec0da881517c22cb4047849d097e02545f382650695008e004852711e64f741a0948306c21c2c5d288ad1162205463e8fab014216f41f3843307d9007623f8527002206cc34680b71b761c2c00e87c1113220e465086e6803b002400881b3016e11fc479859114b9004604380910022008c04086ff172a007448a803f027a1a3404f8099005d027e00b88e711d6235c46d86031299026604c8a251bee288450e809f1445026604c8a4d1462293c3018c4716c6253446a8889111e221c199834306820ee41e087e315de2f742fd8b170f260d6c1fc807c813302a471b85670ad2023451a8603188e2d8c69f888911220d0c1a083c1013231f41f68d0881530bd41808917107616fc2de839f0dce227c44c8283102a1f743be91e509e60d6c05083a717390206004801d122a29745328a3912ae28a45618a1680fb13cc27d819121e100be0548a6680470024017801d027a021c0488011004600fc03e8a5314e228e49ee893d0dce227c5f09015142d01f6017801d027a021c04880230102221c5ee807c8103311c6ad407d805e007409e80870122004401182f51392273480a89c4805f007409e808701220044011803f00fa00bc06b8f811512210c19681d30d8222244438b8d17ba02045b180a9a7f602a2040c01d0a2202042598e37076217b2017c01d027a021c0488011004601f4055802f0a2e06da055c03f24e606dc0558301132502ae2438567060222fc4cc809f988e01dc4448161235101f6004803f14a629c451c8957127a01f44cf81bb062e338203ec00914a63e0450b832d1b5e405203cc3430372338203bc64f23523a6c41d840680c337bc243809f1d7e1edc3ef84f68047002401f8a4f14ca299c28b82f5060227444cd800914ca3e04509832d11262d8a008c023015602d406a867d0022008c055843500f202440438077003a2454560803f1d9600ac3908ff50aca04c403e806114be20ac5c380c680ef002404385a500ee111c26484cf22ee13b203bc01d010e02442ac8077004602d49da801101ba0174066828881bb0ff41e4842c81ab035404140b58012008c05581628047021c04880790046037405a8aca81bb021c048807900464c9205ac087012201e4011801d027a02d4063888916be2c8c1748b9081ab477494391d281a3293c53385172891031e623886a816b297c4fe88d901aa2db2011c01d027a008c0538915016a031c4fe8a4d14b2288c19988430439031e06388890d82311c30d8a12818f245401f8b5f16da0c244fa40b594be28ac240808d1431008e9e48023111202266ad8b73079901e6043808900ca01e400640ab80ee19f48d080350f2d0226004801d010e0244538893d14ba00fc33e813d0112280c5b68333113e226440a87cd142e35ac51480a7092227b41b182e7062203744cf40a7803a4b4c03980af05aa0aec0d291d08113002450b80090cfa029c2b291a113da0a9400e8087012229c449e8a6514ba294c4798077040200fc09e80ab06860d0405a8a290902405c3278088816b00240488a71003a04f401f808700ee)) (q (ReplayFast.packedGroup 6 0x2ee0498f7b1f020aec15c80d900ba078ca14409b8d561ac410780c4812702ec5448f810496079405d80d700663e04544824b1aca3b4c0548355036a044408780e305860a9410083050f961e1c04980af01e2060c0a9809a8177024417e80f9034e02ec7bd8da6817700cc04882fd01f2069c6b28073057612cc257834d0852073c05d803b22f6052405541518072014c10c40bb85fa03e40d98369017602a40b78216817706cc05a80870176026a087c0b5021e00ec8e7802301ba0af407c81a71aca054406b91db059212cc05480f5010e0ec424392ba82a300cc087803b02a20af407c91cf004600ec05a80a9090e0b140f588b7010d0b160198039239e469402991ae857b080417e822f0121043e019810f015205bc10b80f920320bf407f8090842f08f4019807309663c94969824d05ae07ec10641a786a63f020b7c03302a301cc0a4c2bd0576092c1a683551aca12bc259846f25a612a40a980ae821f06cc04d8db106c20da40e7834d064a0aec15c816f02a2459204dc073047a12dc15d8149095e12cc1a68f7b1e4a10a409e824d0de6069c2e68a99013500ce04180d700f6476c0da83151aca12cc792821701d202a40e7803306c60b140d983031b62043c09e42c5842e00cc041807b23b602d40548dcd01ea035c18a8d6509660ec4184803b239e37bc0cc8821167e351c0434217810601ec6e691db036a0c2c10b4033810601ec06b831701c602bc098832d23b6373418481b501d203d405480b5029e073c1628303036600ec8e786d90332008c18980330fa50c5e7c08082862b0d4c8ec403388d21fec63e8fbf0b8614440d884b3024e0ec40194217810601ec8ed8dcd061202e4174888713e22f7410b4303810601ec8ed8dcd036a0c2c04181b500f637348ed80f50152073c36b8f87165e0c0a185c0b905d2221c4f089e513b62cb47c343098f8a0022181c6ff010606d403d8dcd23b6035c05c80e900122f9c45587cf039e0c0c8ec8d650dee1bec32c80ec86070cb46be8131015d0be63368b2085df0bb448c813d0492106c8e042ed895e12cc2e6841b0499094611e825122c90b9e318883085cb14746d941f786ee19dc0fb8b1285c7213c54d8c4485c3459c09e428f851e35f216dc0cd016a037407a80090fa90b663358e5285a7120436085131829009e7a78b27004d0b460a28248859f0884113c211044e0932166c20b04990b2e3978904858f19a48cd42c1828a04f215fc3db0e5d0ad610f824c8567163405a42b1829a09220b3c16710190aae2bd93b085271e942e34221843a088402e4291843e2f1a147c1310491057e0af8e708517321407a4055801202d402a80a8851313cc77885be85072d642298e7084fb053409e4081965a023c04042798d761ae42b58f2b0e0d09de6dd8b830e0909d61a68eed16f108c6179809083af03bc382803d0bfa075c19a420d84620834015427181c603fc73e80a883fb0934967813c836b0d347c041a9837206d449541259112221c5998bdd18c212fc05880e3057a0b5c093820903f90276072809c819302cc0d4409d802201443cb809d024a03247f182710c8a0374139c301133909c6638802e819302dc686409d8c86015e3cb803b1a1a027403992d3015e0b5426781a512ea0dfc389844d02a6015c6ea409d9a1a02743dd87132051027680d87970e4225d48d092d3099e132c226809d153e375423d80c923b104963cb801104e21a1c09280cd034649ca138c975205200aa136c433090e0f843f687f10ffe1e3c0788ebf1c8213d2134c51504d105e635e8904814b0f7c3f687f10e863574332405180a20254032901b0149014604a8065014a37b4136900d00a21c5485640198e4a00640bc879684df144c046426d812a019416d805084d71b0428e8a9c84d31464423426789023e4480342638c3620d2130cd0504e639aa000c5f91ce62af4000834a84a7220c6598bb0808b08441264043808a010a0e0c607038107fe2b381fe83d300fc0f4407d8d7601f203cc52d00f1052602d8148849f13bc2af415389de054a09ec50d02790936283813c8493142409e4247a5be04f20a6c14d0279050e0a1813c848b150409e42438a8a04f211fc549027905160a2813c8297052c09e423d8a8604f2119c547027908c62cf813c845b163c09e42278b1604f2111c5890279088629f813c843f14f409e421d8a7604f210dc53902790846200813c841b166c09e420b87fe04f2103c6dd007e2aa2102c6dd007e1b9a101c0131235000e28e800280ef180461c40498a5601da021c0430091070600281c083ff1b4465c41e99906033203ec6b900f9079e36a843683c3187c7cf41d98a2e32ea0e8c6d5041902162408084838713bc1f541bda48202620dbd2f7005d027e04f80ee835f180c62f40bf802602fa0d6c6d514f906ae3358b2a8353005c47441a1802a230a0cfc05b03cd00a6014803083332a3406e418f984206ca0c6c4bb01dd062e6ec80988313499c0434187894a03320c2d32b036505f6543809482eb155c01f417385ea02964e28175139205cc0524175939a01940ba89c50602262473581eb06022624933860f06c205f41e785b103d905f66f6806503f603fc93384cf239a387c0f6932b193a04f20bac065060234144c440a5939a019425b80a513a212dc0f68d77110e038c5968bdd05b2) (ReplayFast.packedGroup 6 0xdb401b8109001646246af819b02f60f320a2cd5f044602ac124820b028a017200ac3bf05f206a42c380150e0d05ee3a88887165a223c439888916662e3401181b50291042600591891abe066ca5640c581ca004c1b4866b13fe002c0728013006e19ac3388a25004629645098f4f11122ccc5c6836d06de1af41df810f09022c44062403780460dac1b6836906de0d8400587511112223c4438b3310e62bbc0c48037021227f44fb88cf02f627ca0cdc34d168609d2084c88711122e34599888f10e604220bdc3bf08fe066a084cb2d02f6282c4ee904b23120424167814d045a06ae76e802a82f72cb40da8a33210a1af40d5817a836b16d436e83bf035200545b2810883531b542408b1102de1c1c983857f0d7a069e42389050d25066e84293070d7a24144544037801628245118037143906263a88889171a008c33586710d7a28940bdcb1b14b228d450983bf183a11fc9838904818b4c1c062401380261d444438b2d1a761c2438686d511fa15940844015a06e1adc1df8ac7183a013c98385350c9200541734127970e1d4201bd3551449004e072800b024e00dc009814985fe0c0417489b513323cf44f340138cd61d444438b2d002606b411181491fc605de180899a8293221c59681ad0156082c10f808309aa019206cc6d711f9004e33986710d7a12dc335802301b2052417f8153002603c479e89aa82a716d42c38153121d052635e83010292284c009c4811e9e0efc1318889260e004c5c689050bd1057e482815e82df1204747415f88d6211c34c40d98cd621aa01bc0e50cd6296407280230016049c33580d9006d05562c28d7502a709fc47e40d98d82221c596888916662e3406c8a12806f1b044478b3f11122e3433986710cd61b343b082ff060200dc50983bf05d60fd20a4c21f13362f440c441378dae35d206cc1ad0b6a1b741df8a35031a11fc6ba8c65206e013c06c8c1c825b26b479e8990824f19ac512410f8446042610f82b081cb28540058a2700461d4452d8889077e066417f830105ea26e44ce89d31e7a48643fc40d9a60e08e440640c5920a3072055c223056900ce7358274801b29a49748bf68017002c0088127018a00bc04380330016014405581cf065e0a5401d86d9001a03d4077802301ba0bc417980f90122057c0548009090e1f943db879f0f3a214c43787df0fa22b2477380e50e2203641b28e730cde357408483db1af61fca06cc4870fca214c06c40e58db204dc1b340d98e9a036432389050bfa1af4143949a81b31edc3ef87e510de214c6eb8ef30d3209a4423840909e502ae00580ab018a00cc02880d905ba03a206cc37f08dd02ae00591710066014401d800d0046031407780b5005e03d405480dd0012021c2438469202a0f6462c86c5103a34a428a8b8d0cde19b438881a880eb06e428c8b1c8017002c06280e50506049a005c033030a01d40058033018a025405481cf052a0da48434075847a002c03a800d0066196437d8d27078e12cc25680cb0155002e019800b030a359411e800d0daa031405a80a901ea121c8c4808706c22f92062c00d006605ca02acbe713c9002e03a800d0066196437d9175017a05cc0d9802f0152121c36a800d001203d40198095016a0194161808717ca324c005805506de0db40e682f1157902f6105827c80eb00340198157018a01d42888173017901d60628023001a03b40ab8033154a1bcc3218ab102aa03f40bd817109663c94285817301de02d406e80a9039e03d41b4827f08d201d445788b119a621cc63e85150795031600680ed025902f605a80dd039e03d400480bc801b049c80d8d63001901364e4857b12e50036093804d001a13440d187be801b00cc062800c809b00cc02681b301b2073c1b48033012a0a54054854d01ca137c6e484ad1e4a421c0fe40e58066003206cc0a901ba06cc05a854d005e036426f84ad0762066c043866b21ba0f6432182530df605248ba40d9815203740d980b501ca227404340c58066048a026c04d01963722026c033030a00cc026939f018a008c360888717ba2cb400d8db9269a0f6499f40c58a9a00cc06280fd1a4e2ac437983c70966470406c40fd82f605c42598f25027903162a68aa5018a3c9412880fc818b07f412685cd095d013601980e500461b044438b2d024e1534087804d0df60d44062836102a63d4c16a41538066049c072818500461b044438b2d021e2f74062836102a602bc07188dd2129054e76a82d4818b0bec062410f93b22f144e440e5825a1534072810f22c905461118f270499052606582ec824f00cc032410f8582051479280fda3820922072c54d22ea0bbc57d8f791e4204f206cc9190491035e0e481a0818b264c00d89a28177412c383856b1461029e3018a60812729844148a6880af039402b4033817603142aa80d701b200cc237803301260dfc05340f18602263a049c0d7017603f40788033012650a402c821700e64b4c23780af2522054a07ec09301ae50a405d8555018a01641a68d6d0dee2e2c07640f181ae031405d855501b302ac4bf40d7818a00cc54480d71f0208bca0f80af02ee049c10481f2818b15349a58093018a0c0406c40c58066024ca1480c51ac600e40298151042a07ec82340d98126358c4ce898f0c4203141a6854d03a6384c259899907621d4a062c54d01fa)))) (q (q (q (ReplayFast.packedGroup 6 0xda40b288b118fa22b45f0800b013203d432c8f7b28e2144411f828b00ba02447e082712031013e032804d01d204840d980330cb206d40e786d700f6013c119820b0df60cb402d870b05c222aa02dc56502f1013e32c8f7b28e208fc57e404d802605cc0268a61031e0364360404d809e028c009800b009a4b14051836913fe180c623888f110e2bbc5ee8301131a02ec997918e809b004c0b981c10066013c00982ff0602016c36b804d136a06e44cc404d8dae013401986590c0648042b280c7047e08cc377805d0572078c4b3942880b7028c32c89fd135226343018c470822223c443805b041603245778b2d0aca02ec3868acf058d070600981730066013c05189ff0dae0bfc18089b7133606e620880c90aca104c90040c984661964063c17928e1028e0a680a3046602f2051cedd22ea0c94194837d044a00ac02e8211047e0b02027d329002605cc01981b5009e1b5c96a404f806606d443587551112221c59689110026002c01981b5037a2dfc565886b25aa19642b28571288209dc05185750aee19943f887e502f23deca38823f00ba0ba44f388cb018e1d944478aef009e269c0f18a7e809f07040ea804e81471dfc15286bb05360a8c15089e711961d0c0638603077205e4444930728e22ccc06480a2836b19640a6834d178e0ca411f823328a106a663e8da883371494416417b8a2615ac36a8b5503a206b43ca807702eb20ec8c9407789022ccc03b412b89022d542898cae81db28844b689de8193144411f82330936127402e822b019103664478aef1112002c5168a6106020ba44d189f114d2180c05d8b9500de1fe205dc04304c20832051cb330fca0a8c19b40778fc6127409d8f548087341407f81eb088900ce01980870256002c04c80dd002603d40778157005e008c0ba80bb0daa144c240870705b222b445588af04f2028c6398815196201dc3f18873175a220c25084f31af6010c0e680d902b20eac47f40bb82ea00cc01780870256002c04c80dd002603d40ab80bb039e0da469d8bdb115a22bc4588c731a9621cc63e889b016902ee00980ed017505d60118033005e021c095800b0132037400980f501da055c2b2856b0aea15dc026809502ea073c0bc817b047e0b420bdd175002603b46e1417984660b320bac6d706d234ec14a832f115a22ac457879f18e61f0c65887cf10e6120c2428711175a0c446bd825b03ad04ae019801302ae037433580868067004c019817281773b1c11f823322ea370a019c023002603b40ab800b009a00cc05d8eb9199d02ee840851102ea1b044438891165a31f42dd812a8067004c076804d02ea055c0058e8b1522221c59680bb1a761c244fd836106d600cc4f2412b8d8222243f1908102ea01342888dbb10f615ac1698f550256079a0b3cb7711b50136840823f04663dec6e140138016004c0bd804d03660264870809502ce04248708095039e021c054847f199220740cd817881130774436404d809a004c8708184809b004c0bd906721c202244438b2d02f20bd4072804c832b065425c419b855602d20c4d119139d05ee00990e100c905e6399821f1725059e833801282bf052c1168248828b0ba44ee861b13cd043e207830e82130bcc17880911e7a03e2072c1231e7a37b206cc6d50afe10e427940ab84461322049c2fd0121018e7778d2d0502077a00fc3b912850056403815e8027002c009809901ba06cc05a80ef004604d40178015003e0d841b7836906da073c8c48d5f028a066c36a8095010e19ac031866b09021b5404982d927da15fc28f817881270a5c14c89010be6214c5c68b330125018e64d8f3b07ae0f4c14b82990079007e00a8013005e002c04c8135004603740d980b501de021c335801f012a018c10f8223049204c4748810f039d018e33586d509021c2445688af18e62054658879f10e62c2c6c48299055e076c48384a0803f004c017808701ba06cc33580150016026409a8023016a007c06c8709115a31cc6588cc71616362432181d303d602ac240879f029e341492f401f869a007c0728bc71abe17541128329268a018a072c66b0c8619846638145108a1b545a440c585fa03e200ac013005e002c04c8135004603740d980b5015211fc00a836106d2073c8c48d5f03360254043866b26aa21044298703171a2ccc3f28093a4562c2a00ac00b0026026405a80a908fe00bc09a80dd036603bc2da86dd010e19ac743935521be214c3248647166631940b3849e8027004c00a8a07001601bc5308a2d14de286c7a7888f15de2cfc4448b8d110e188447d8a69012602fc51e80e50be60f4c062864301564caa072cf4f11122e344478b3f15de02fc51e8643110e188447d82f705ea0f4c4ec80ab018b120436c930705262412055c21f0156082ca3840bfa6aa0f6417b40378dda0aea00ac00b002601bc5168a6f002a29845378a1b1e9e223c577862111f629a404985f31b12190c3248647009e0f4c01b85fb03a607143b18263016202fc80489d8806f188417a930713b2120414840159436002c5168a611e9e223c59f8889171a4ca400a82f7079e2fcc95940159436002c7a78889166601bc3a580b110260612009c01306da0da41b780e50b6a002c36e8023006e12dc062810913ea27f44f987511112223c4438b8d166621cc5778b2d002a27fa084c36106de) (ReplayFast.packedGroup 6 0x2cb45ee943512a2242c32881af046e1b9201bc917111100ce005803e8043083400cc0450492052c0154013938e11fc4e4400d8902371a005c00d002200640178087001a00ec01980f50016026428984810026014406e80230042015c3fa883b016a11a401b85c480af0064006801300a20bcc048800b007600cc07a80650132144c2408b33093a0aa43f286d9039e01361bf80f68043191c1e0802102dd00de1df81e108d240cc43a4033801a406c00980648033004c006801585ea0142009c04d001a00ec005801301321204152802f006603d42898037003202740118d0d00ae1bb415d8015057100de006803b0016004c04c803301ea144c0178481006e073c0a786d927da02d201bc0370105013600580130132003401d80a9006603d40438011009a037202ac087158602d2027c5971e2225d4856404d887602d201bc34d1d19005605881d3093a2ce42f54013801a00ec00580330022013c0098a4d144612043a8851311122ccc24e80b1006e002c0068011009e00cc0098a230ea2224463e803b149a144c2408fa51466159c58e805b12dd004e027800d002200ec009805509021d444448b33093a02c400a80379a1a00dc02b4015802a0154006803b0902004c008804f00661d44444889118fa221c4478aef10e601341618fa50046018c04284810db21e942308b3309360ee424e8b1102de2f743f1808d1b5201dc2e387e505461d0c38282871ce6069c03a80a4810b12044448b33093a224463e888717ba27dc2b38b1d1c8606c4092898c80ef28d42b38fa9001e435c721826c80c7224463e80f3146e09cc2df805b8362049200ac055001a00ec24080130022013c019875111122ccc24e80b1111e2bbc4398887011a0a945288615002a343404e8057149e06bc3768b02802b003401d84811eca01344fd87a500222944599849b07721274588816f17ba1f8c5188a4f162e07d42e382a30e7e20041fc84f309f615f40ac801480ab004c027804d0066003400882a500761bfc0058a21144e062c4fa86c11112221c44887e318fa01540318d0c80ab11845ee86d911ae2e5450e87a50ace3ea45c785bd09e604e423383ab0205004e0278033001a0a9401d8511210201542898013013a015c02d8a4e802700cc0068011007601542898a510c2a002c0278751009a27ec2408f65110e1e945ee888f15de2cfc439888916662e34471851b0a3e0a9416f8a4f017e2c5c0fa82a30602130c24a87a1100e24140098ab880ab1444840804f001a0a9437f800b00aa018c5ca4055801600cc006803b009e288428c851121020a9402a8063813a015c512805b835e1bb468c4055809e013400589f500660034008818b0d82221c01d86d90f4a2f744478aef1112289c51088d7143a159c7d4800f144a219c58b83db0fca03ac15182ca809f4bdc005804f2482003401d8481011a05aa027c04f001a00cc01d85131595013e0059240809b00341a683b68067003439381ca802711ac031400d8016004c026800d009e0264017848103661b5404a80f501de00cc0e7887b052a383a019c5130daa15ac1838055115622c40d4803280ab0c1c28986d50ad606b4385817500672ccc56f8032809f003402740339666120424d83b904ae24fc03b400d801a00bc026800b001a026424081b30daa004c07a85130ad60a9401981cf10f6334c45688ab1162021440a87e318fa127424d8e011eaa13cc14583b9012e10c41fc80c10f0a2012019c04d0016003404c8481002603d428981b3069a2aec408884a801b0134009800b001a28b452b84810a2629840468a1a801b003402680330d1a004c005805500b6120436a856b0a2602241b4887b19a6480409588ab081a0fa43f184f3074e10c41fc8ab708d90226289856b09021b5404488ad115622c440a87e318fa066c24e849b09e63d546d485bd074e0e5409d40898a2615ac24086d5035a2d54132870702f60e641cb843d0511016e026800b002600cc0068055090229345278603188e22243bd87f880ab196402a8a23188e289202ac887165a22243f186d514422d5443d836113ea2f1c5bc851102620c045c7810713210036026801300160194006805501ea06cc04c80e90ad612041144055a652490417489e513ce1ed44f4400d809a004c005800d01ea06cc04c80e9039e144c240896d069a366c456400da652016c02680130016003406f88ac801b1b5407693bb00aa1ed4006405ba6520134009856b159501667f285aa809f004c0b9404d80661a34009800b0dba013407780f503660264017804f0146073c1b48059012a016c0438165115a22c46398c7d016a04d474086051d2617b404485e880b7013400980f50366013c05181cf06d2002c04c8059012a0bcc04882950dae00bc2b280090aea15dc07f84cf016a04d40438f770c0a09340b6851102624fb4748830d0906121433b87d1007a31cc5924059809a00cc02780a3039e0b0c0d986590d1a004c005805b018e01642028233041603240bc813d041a42fc93882d481930da40b288b118fa22b404386d7013203d407780a9025211fc5d28be519260a8c15083db000e202c23686890b8606ec064405b8012016c7bd9471047e01747e080d2819305944568be1010e1b5c04c80f501de02a4094847f174a12fc15182a101cd031e02681b30066013c05181cf0026)) (q (ReplayFast.packedGroup 6 0xdc5128a1d12b228220f6c27900ae15ec50e409d96be29344fd828b0139070e19c807680ff0f8c03f41b99f9a2d7c798899b117e266412b83a4813b293c04e8a5681a71594069417582ea03920dacb5f026906163188ece827f4bb451141018a4614842fd813f020105fe4f989f511ca27f2037ca2d00de0e1c51e417d8a3a0a1a0bac51d09c9030e5b080c282e74d2c009410d91de00dc513401983a6006428b810d14a1017e02f8a5082e3070c07b4167806e26420afc16711ad034e009821b01a6082c039904c827f0a8c3974097971a05bc5968bdd003f09b43018aef293a0a8c1298a8306e6007c04b41358a620cec102410984ca27ec0dc8827121903ee5278851289102be00981e30715029e0538a6880cb2e3458d8b5f13fe281c4fd89fd131a018ca26945904ae09040dd88270d7a09d2028c01300e639849699059015e05c40754045854a004e0098064802b02dc02c4013808a014400a82f101f20bcc0488109002601c61bf80a505aa01c407d87ba8213005402280510076042405484870026037406681cf052a048c01741018a42148c2fd87f30201048e97681751131005600a8045808a004c08a4045830a048c00982f502fa27444e9804513921b0426689c48247004c0b98114823f149c11c40318b2600c2080c7af0369030e6d080e50a3a288204ac2231fc502160af8227005500d613e800f1c2e2c7200cc9fd203a27ea009c011006a02541188035010e0a0c05480650032025400984df019a047c0d98085039e05fc243857b027e07da042c4df06d20a5408090870aca086c0698f25010900d609182f513b20a0c4e489d1003216d403282c30d1a044417f89c507b2183c0f6805b02d2223c4438583167e2cb411f84b8803305cc04a823102220a0c0b98009015203d404381b3012a03bc0668065002600bc24980b50c0a0f64171869b0cd20bc408f80f903fe040403c81cf006a006445688ab18e61f0c5f08cb116be028c60b85f90c6217ec35d848b111a07143c180c28033019409a83610031072e0e580f3022603dc0b4c05b02d10a0e032810985060a44084809485230114141428b8676148c9b6428382e602540328013050608c2144cb5f1e623f3403b42878a2e288210ac37d20510846288819b844652a412641798486017209fc1cf036603342889143040a04fc32e8225113e226433486750cee19040bc8b2d0fba0fdc14c819b026907de478801283570df497f417f8436057c0a68227035504ce0c8813a80b342a471d8ecb1da204ca00cc0c9029a08547b8832500ba05fc00c813d04220162019c03303ed0a0601982e4810300cc040427d80662e3a005c00b05b5099e019826684d700cc135424f8016093a0b1c00b02c509e6019920084ef002c1bc401d8016007203cc03300f10126019804880c300cc03040d180160342038c00b00e109d6019844084e300cc1ac41c38016070a0b0c03302c107c600581f084db00cc3d2426980164fea101c0330405099601984f084c700cca1a425d8066158a12dc0331785095e0198caa84a700cc4a841ef806607ba128c0330741092e0059150848300cc6dd423f8066510211ec00b204508e60198b62846f002c661423580662e92119c0331ae908b60199020845700cc12040e1801603820f4c00b03d108a600583708283002c0a041198066046210fc0331e7d04fe005813e843300cc46a42178016248210ac00b0d3d083e0198d2e841300cc9f6420780162d420fec00b253907d60058b9083e7002c32541e780162fc20f2c03326610786019859c8267002c09941878016061a0eec00b0759076e005823483af002c43141d580664b1a094c0330251074e01992bc83a3002c35441cd80662f920e5c00b2421019e0058066822b002c08a41c180164b5a0dcc00b268106d6019825c836300cc91641ad801622f20d4c00b2581069e0059234833700cc3b94193806625220c7c03312a9023e019808e831700cc47a41898066324a0bdc0330f3905e6019879e82eb00cc3f0416f80661f920b5c033122105960198ba882b300cc5f3414b801623da09dc03309e504e60198312826b00cc38540d580160352098c00b13dd033600580cc816f002c05b412b80162682092c00b145504860058a6c8227002c533410780162952081c00b14e903de0058a1881e7002c51d40ed80660c42075c00b06b9039e0058a5e81cb00cc37140df80661b9206cc00b1379035e32883f081a7086c12640c9848a02f2063c20d018308440b640a586fe42b2051c0330ca21b9411b85ea813b00cc5af83390c062f0ca26890b0e9e2e9a04bc0330d760a8c4a887670cca1c146dc88050e860fec1d7408980662f7459684870af6412c047895104ca0e5a042c0cb0969004e00980230016021401780cd002603743228095040e01b49c540858026005400582f5022501de01984888027002c03b8013003901de0b98013802600bc0438099012a02d4036860500ee0194042847f090202a41118fe3046102160198f4680ef181404c86bb054e0aa459e40758a5e2422031c0330cee50da02dc0330b0a48040c98d76802752b4008801280af147404f803680270bd44e789d903122744009804581ca019201bc0370d8100fe3a991610472035a009c00b0066275c46389c900261b046498889111e221c5998b5f15de) (ReplayFast.packedGroup 6 0x41dc05180b90d8208e4321888f0a2e026c5778669056d005e24080168177006406080e701fa02bc07b8b73111e2bbc30d810302220b0c0e580bb0225030600c80c101fb004c9da814d044203ee09e808504161ab2070c223049903060608145003f00640a6801f065201ac1928b850c7e05b2060c0190182104c3608889111e2ccc57780e11c8e02ec1ba40e18826025e00c814d1dba025a031c4130d8222245c68b1b110e2cb44478aef16be288c5048a21144a51644278b090482018c485882700f103060098f81019241da04bc01f00320534192836106fa09e401585650181007e0098019065a41dc11c851101790066070801918e2025c07d82730c2a191400f40fb8026038404b80230d8222245af81d30a22398403981a72099038600c80db860204aa00fc01f01f600ea04ec18d006d006600f803b013a029c04b80190a6e14740e98127113d0066009809d012e2ff40538a891f02092c0b9801f0076358400c409d82220274057809701c2004c04e80af012e06640db8645059202bc00f80db007503ee6b08174813b004c088809d05923cf404b87511112223c5c68b3f15de03840738125024203dc07980bf022503863a8888916be008c00f803b021a05fc5f6813e813b007c01d809701c21d444448b3316be006404e40e180262a247c0802d034e092c1e38116802f34fc00b803681b3120413781068187030c36040978022007a01fc32d0145007e00f9337007e019605382ff0bad007e00f803f00830c04070401f812e0194100803f04ee008c0ed80d91e7a07cc0c6801f0082040a06cc065007e008c13b81570d820da4444888f110e09e45af8aef165a159407d81b080cb004c1618111007e00b4164802302ae072c03280fc803f1b044438bdd165a223c5778889171a11fc06c80e7003e044a06ccb5f026a036207dc03f00860742075c75111122e340118a631836296206fc2171435028e3608b6101bd0106022847f00461b044478aef11122d7c5998b8d110e098c06c8a6914c229bc5c08041014609b40d040d980462e3458d8b2d16be08ac09b82ad14c6070c52d40b98026108c2108116813b05c4073403f807e025e994809d01b203ac17480b913b627a446589e113ce04744ef8889111e025c44340eb8026020c1648a8481b30c2c994409d813a2a1404180af015a136418082e90172276c46589df11122d7c48b8b6d044614441248143217e132a056c2c900250276057809d015902be1748130815b0ba40fa89e913ce079c3018238813b020c03fc02d150900fe03f803f28524cdc02d916b0c3a50a4a2e81110d1a1b044478887167e2cb40c582ff047e03fc4d5406f80263e04544824b02e5016e1308e6b09b23a941c7403f802601fc1618201007e044c081830102560b2479e812503fa03dc079826908261b040c4805b1fb6223c000caef000100fe03f809d015e00fc0bb92b3015a1b04444888f110e2bbc59683011666057c5af898d132626644c8833901d500fe057809d040201fc346811108261b044448b3301b200fc0fb806e81b3011436088891666057c4438b2d0f9e2d7c5c689ff14d229645098a25146a4cfc1998d3b0672311423f822b04c6055473a826d092a097c15180ec807f1b044438bdd111e2bbc59f85b5007e28f450d8b95145a0f6469b8c17162e39cc0ca403f8d8222244438b2d111e2bbc59f823f007e288c5198a11045603fa01fc045047e1f3c5af8b8d289a096c06c8369066609fc07d80ff143a054c0c983bf032200fc09c40ff8b6a055426240fb96be5164599815f1412282c075c26302aa01da06cc01313ea485c4f983bf0ff102be03f8f3d02ee02b403f8f3d2566027405780d18d8222245c68b1b0602059a057c0451e7a05dc25b82010b6a1b04444888f110e2e345af87cf15de2cb40788301029208fc4c6812d077e311413f83690666064c584803f0b0e064409c409d802601fc1648177013a02b63018c70813b004c03f82c9256605dc00980290592080407886c1110e2cb44478b3f0b6a1a34180823f131a264c09b818b098900a600982c909a239dc05782b901d60a3499181fb005101fe03f809d014f0bfc06c409d80fe4cdc04e916b014e0bfc4d98cf51359029e009822f2851027623d942880ff02740898103020e06a418080a7024a01fc0798269046901fe04e8301025609847358e5f197a01fa053c12b02060b0c01684130395027606880a7015a104c032c0130d822224447888711222e1c5c68b5f15de2cb463e8b1b00ca02748da8f8081a302b407d841302fa1b04444888f110e22445c68b5f15de2cb463e8b1b01a205d408f8ed9221219443278f5f00c60a2408440fb815a00b418089a3131a07644cb40ad83fe03fc053c1a501f6227c44c8be1165a029c0d692150c0617c405640fb81f6180c76c41a58d8222245af80fb023e3b64360888916be0994599815f112231f44438bdd165a223c5778b8d0ca2193c031825b02120a245188a21175e007e00f8218823f281c11b8b6c81ff07fc07f8301133626344cc899713220ccc301811e80cb0c0403289a30372265a07fc2611cd603fc106838f099e06947bb816c83ff014407e83011336268c4c68999132e264c1b486030ae209e207ec0131f022a240d3824b03c603f402e402d805a004a0fbc6c11112221c5998bdd02be))) (q (q (ReplayFast.packedGroup 6 0x9c05680290105010600181cf004e06cc0438003008202a424985b5005e02d40698017003e0da4199827f21ca438c45688ab082e19442998be10f9e057460b86bb0271010610d84d102a1009e0018087003a009c07c8093002e000c043802f01f2181c0e781b301ea0da40658037015200240b290e3115a144463984b30762178c08b4037800603e423d812e804f000c00f80170402073c0d980f501aa0da4199802f0d1a009c04881bb01060144054800902ca43948718079116222cc32184170ca217f463e87590f7a20242e183a308b609ec14286b500d209642ff869b08d9009e0018017003e073c0d980f503b20da4199802f016a1814171802d015200240b283d9039a439403c88ab041e1aec32881850f9e04e2010c00300420262012c0030132082405a4021982202d200fc00301dd005e06680038826005c00180da8033009404d814d032e0092006c01500e63e0a001c017000650a2002c0c9029a02ec0358329004208940bc40038006015c01d4003802e010401380430d1a0164001805d003d000e00b86c111122e3458d888f15de1f8c5af8b33110e0064183800d0a3a400c803803702ce064c1a0849b01ca02cc20a8203009618c4002821f02de20143cc8003087e013a02ec017012e4aca02cc0172525010e0218057804e005c068404f87f201f2021c019002e053404182151dba031c0154027804e028c1968012804f005c013864518e1009e00b8027002209ca01fcf63021100560088014804f009c00b803f2566020c0bb82c30602264c2bd816901e100fe00b8019006a020a01bca35011229a201ad2d300260b5403983ba804f005c0208019002e03f407f80c9029a02ec02e8325019e090c0c04017802e00d40c38035015e00d4013803f009d009e01a80e70086005c090803b0206009c079803703fa019c4478887011e2bbc596822d04661b343d580a70402010c1618035002e08f408985f5035e07140fc40278076005c01a8121012a041c11e802701ed010e01a803f0086013e05380350032005c0268103024a013c079857b02c5013e01a8019002e013408180e71e7a036410b4043806a00ec0818017007e049407381210296010c07981fd00ce221c596822b046608b435e8905040e4c1a021c03b006a005c735811306c207a201fc019006a0134053803502060b0c088802d015a072a01bc019023e02ec1618035002e044401d8037048a055c09681ca806b017c00c8035009a2a1201ac03500c6019201ac06300be013c021803f006a16d400b803b03e6076c0c686c11112223c5c68b5f10e62cfc577805700b20d141ba810b017e01fa031c06300bf013c0218035015a01c405e805e80e3005c00c805f00e200d40568065809e010c00b826b03b5017e01d8057006a02b40278043007e16d400b81f303b6063436080a31112223c5c68b3310e62cfc5778fc700b20d141ba80bf1de60d041ce810f0d31016602786c111122d7c0f0804301462ccc7e3888717ba2cb423f822b04a608b40824057809e010c01f801714de23bc5318a370d82028c444888f110e0d041a18aef165a08cc03b8a5a809f005c53c40438032013c02680431509013e021801700ca046a021c035002e02b40ce8043007600fc08880568087010c00b80588087005c01a8019015a0674021805f06fe029402791ad035600aa02fc017033a00fc088809d03e5010e01f8035002e006401d81f30d82222459980430a2208741108c61017602c409340438f22021201fc03f002e008c061403f80be010c01f80170046027a061c05f008600fc05ec0bd1ac2039205ec51d0379027e00b8111021a191497b405f806a00646828e6b042a068c5cd405985d2077201fc03501963b4c6c28ffc806b00fc05e817d00b2005c01186c1013e030c44488871122017c5af87e317ba31f401a40bd8076005c0ab803f00b2076c0eb8cf503e501fe779825c806b005c00c83070a2e07c46d0827d006a08142b3848702b61e6411d813b081618c201fc019023e02ec1968017007e104c02f82390a22145c05e4059802e02dc00c807f008601640be80170046055c0eb856b04f20e4c11c4043802e00ec17481dd002e008c01d807f03b61b044478aef04c2037c106804301d501fe016847b00fd005e008801680273984009412da3ba004a095c97f0025049e8ec8012808b011449a411f9f02004a039c0730025047602281a0822f2a240094109833e004a07fd3b5002503ee8dd80128183474c00940bba0ee004a05cc04503bd026e1a48012811b078c009403f80263e04209803e804b088404d4017802e029c00b8025150900de009821b2695009600b802500c600dc5308a1b145a120428e808c806f018c23d861d022202e404f80370d8208e40f68a23144a2224447888706820dbc1a18aef165a01da05cc51d0a6d026e009814d01f5018e1178012804b005c30e8097266d005e05d801701ce040c01280f70c361b044438bdd015e004c164812509023cf4079857b0381009600b810301ce02ec088810701ee186c012836104520dac73581ca802f004c05d8111002e0b2403188fb14c2286c516861b006d018e20980130592018c00982c902223cf40fb406382221b044448b8d1636245c920401781aa02ec0888413013605f400b80631459026e009841300322a247c0802d065a) (ReplayFast.packedGroup 5 0x944382401b8006005c00f80a90af6121c07a80490a2e062403c801906da19dc620875b039a22c41a083ed1b01006600b84870312145c2bd8049003246a440e883b115640546f98271205d006600b801f0ca224342fd80811071004e00080130006006400e40138002032405d8012800b000c00d8091018a000c01380050002021c01080ff005100861008003002e026428e8481005e02d40368021004a181478a8b690ca2193c40a81c9113e064c08e402989a2450c0954027804e001600180170036024407a81bb000206cc00285170ad6007401a8bd501d1006e00d8036804f0064000401b8006006c0008087036608040568f3d01d2006401385810afe000c00b8099005e02d4036860500661b3438287a300524e2c88f4029803e005c32880d703260d0c44f826718e60a7405c8b0a804f007c00b800301323cf40748111125e056200dc0030002001400e80cb025a030401684270176093c22180fa800b000c000800500390006001800101f2024c0018017000203e401381cf005e06cc03d805b015201bc04c8dcb002e007c00180a908fe021c30381b300ea07bc0e7801b0282438c5b686750b0a227c45088990cca04a4136880505461d9c01e83fb07720eba00dc003002e007c0438607036601d405481ef1bd614c42fe80430b0a160c38240018002020c0018017010e00bc00d80010052026401381cf008202a4021856500da00e40509359044e0924a1585db048e011c0154043802e000c00f80a9010e06cc13f90e521c622b4328864f0a622f8409485fb1df20a8c15082be8083000c000801b010e00bc01480270b6a06cc25b80390082066c28882210282023414686750cee084c2c381fb08de060c1c740418006005c0138087005e006c01481cf036608448714029802e000c04c81b3039e0ccc133851d0902401c15182a10282438c44f86750cee160440a88cd007900060018017003e006c04c81b3039e0da41998087005e00a4054847f0002053c0b08147025222642c285830fa222b4045819301da079406b825f0e090006001801708fe0444100802f058602d430283d900ea0624020858500020a840df8043036a214a000c17b00020462021c003003e00bc302804517ae06fa020c33104fd00a600180170036026401385b5039e0ccc043802f036612dc79e80e9029e099c11180b50c0a00cc01480410a2205045b686751132161c3e681911af9010626c80e11eee02aa014c003002e03a40e7833302d6438c45585110f9e0a3a00dc01f002e000c0e781b306d20ccc0178041005202a42bd90870036439487182a1115a22ac3288be10f9e040478980b48053)) (q (ReplayFast.packedGroup 4 0x450c0399177007d00260008003002e004400f8115007600bc3228023000a03a404381cf029e4bb41998363238e048c44f88a1113207546398cb110e61f342f58ef301da071c3a340058002000c08a802300760014007800901f2024c026806e801f000c00b8011005e0264036851d031d002600080170022000c08a8009000a014c05a803b010e00bc3228023015a00e48d781eb006202a424383d91efe17e4071885305aa2d7c1bf808b039d00261c290ac800b000400b80030022045401d8087005e191401182c301ea145c43f889f1142228c5f08cb110e631f44b48013015200240028ef3001e37cc03081110695004e0008003016e343408a40118002000c06e400180220002002c003001203d464280908003005c0018001005e001405481b3002615ec04c851d00a900060018005002600040438003015206cc017801b01f2006482588ad19620aca00cc0030d1a00bc00d8019036600740b991430136047a00cc003005e06cc07c81ef015203d400b857b00f2006200dc003015206cc346801b015a007482588ad19624d5405a401d8006005c01294590152121c33a8677003a039410283430041007600b801f0a4614842fe801c804b000c054889f17c2256405a401d800602440548487003900860018017003e024405480d7003b) (q (ReplayFast.packedGroup 2 0x5c008800501d2021c01781150046191401d800901321474140818f01ca0a7c14e83b90782227c4508899000e32c443982550fba2014779803d07f2005c28e848102664642004c00500f60024002800b015a020a005c0110002005c0018115007600bc322800a8013000c00081150012001400a800d16a6) (ReplayFast.packedGroup 0 0x801f0006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464787 : (runProg 6 (evenMask 217) (s2464787,get4 s2464787 0) p2464787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h32 h44 h58 h59 h64 h100 h113 h117 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u92 := (R u28 Z1375 28)
  have u96 := (R u32 Z1587 32)
  have u49 := (R u113 Z2488 113)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have good : Claims4 f s2464787 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z4086,Z951,Z951⟩,(R u117 Z1892 117),Z2648⟩,⟨⟨Z315,Z3840,Z315,Z315⟩,(R u32 Z1178 32),(R u57 Z2070 57),(R u117 Z2836 117)⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,(R u32 (R u28 Z1394 28) 32),Z2306,Z3225⟩,⟨⟨Z682,Z4012,Z682,Z682⟩,Z1575,Z2398,Z3415⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨(R (R Z1028 u5 5) u53 53),Z4115,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u70 Z1944 70),Z2664⟩,⟨⟨(R u1 Z383 1),Z3877,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1234 57),(R Z2142 u58 58),Z2894⟩,⟨⟨Z554,Z3958,Z554,Z554⟩,Z1468,Z2337,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4030,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u28 Z1604 28) 32),Z2422,Z3488⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3762,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1089 70),(R Z4133 u114 114),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u7 Z1977 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z442,Z3904,Z442,Z442⟩,(R (R Z1321 u92 92) u122 122),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z612,Z3976,Z612,Z612⟩,(R u32 Z1496 32),Z2360,Z3318⟩,⟨⟨(R Z790 u96 96),Z4048,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1710,(R Z2459 u64 64),Z3564⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3816,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1127 7),(R Z4152 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2019,(R u117 Z2788 117)⟩,⟨⟨Z473,Z3922,Z473,Z473⟩,(R u28 Z1378 28),Z2265,Z3178⟩,⟨⟨(R u6 Z647 6),Z3994,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1534,Z2380,Z3353⟩,⟨⟨Z868,Z4067,Z868,Z868⟩,Z1769,Z2486,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z4102 u100 100),Z980,Z980⟩,(R u6 Z1912 6),Z2652⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3859,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1193,(R u57 Z2078 57),(R u117 Z2847 117)⟩,⟨⟨Z521,Z3944,Z521,Z521⟩,Z1434,(R (R Z2325 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4016,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1581 u96 96),Z2409,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4120,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u70 Z1950 70),(R (R (R Z2694 u100 100) u114 114) u115 115)⟩,⟨⟨(R u65 Z396 65),Z3881,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 Z1272 28),Z2158,Z2903⟩,⟨⟨(R Z576 u92 92),Z3962,(R Z576 u92 92),(R Z576 u92 92)⟩,(R (R Z1479 u89 89) u125 125),Z2342,Z3295⟩,⟨⟨(R u71 Z729 71),Z4034,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u1 Z1649 1),Z2429,Z3500⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3778,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4138,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u71 Z1993 71),Z2766⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,Z1333,(R (R Z2217 u105 105) u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z619,Z3980,Z619,Z619⟩,Z1512,Z2365,Z3323⟩,⟨⟨(R u1 Z800 1),Z4053,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R (R Z1743 u97 97) u100 100) u114 114),Z2464,Z3579⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3824,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1142 71),(R Z4157 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2028,Z2806⟩,⟨⟨Z484,(R Z3926 u114 114),Z484,Z484⟩,(R u32 (R u28 Z1382 28) 32),(R Z2273 u100 100),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z3998,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1538 32),Z2384,Z3376⟩,⟨⟨(R (R Z896 u81 81) u114 114),(R Z4071 u115 115),(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,Z1811,(R (R Z2562 u49 49) u58 58),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3707,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z993,(R (R Z4106 u100 100) u114 114),Z993,Z993⟩,(R u6 Z1921 6),Z2656⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3863,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1213 u96 96),Z2086,(R Z2880 u64 64)⟩,⟨⟨Z527,Z3948,Z527,Z527⟩,Z1450,Z2329,Z3245⟩,⟨⟨(R u7 Z701 7),Z4021,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1585 u96 96),Z2413,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3746,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1069 6),Z4124,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u7 Z1962 7),(R u117 Z2729 117)⟩,⟨⟨Z421,Z3885,Z421,Z421⟩,(R u28 Z1283 28),(R (R Z2167 u105 105) u122 122),Z2909⟩,⟨⟨Z580,(R Z3966 u114 114),Z580,Z580⟩,(R u32 Z1483 32),Z2348,Z3302⟩,⟨⟨Z739,Z4039,Z739,Z739⟩,Z1693,Z2433,Z3519⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3784,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1105,Z4143,Z1105,Z1105⟩,(R u71 Z2000 71),Z2771⟩,⟨⟨Z457,Z3912,Z457,Z457⟩,(R (R Z1369 u89 89) u92 92),Z2250,(R u57 Z3111 57)⟩,⟨⟨(R Z628 u69 69),Z3984,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1517,Z2369,Z3331⟩,⟨⟨(R Z814 u49 49),(R Z4057 u115 115),(R Z814 u49 49),(R Z814 u49 49)⟩,Z1748,Z2471,Z3593⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3828,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2040,Z2814⟩,⟨⟨Z495,Z3932,Z495,Z495⟩,(R u32 (R u28 Z1386 28) 32),Z2283,Z3204⟩,⟨⟨(R u70 Z667 70),(R Z4002 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1547,Z2388,Z3384⟩,⟨⟨Z907,Z4076,Z907,Z907⟩,(R Z1823 u44 44),Z2600,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3713,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1003 u92 92),(R Z4111 u100 100),(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R u70 Z1935 70),Z2660⟩,⟨⟨(R u1 Z376 1),Z3873,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1226 57),Z2126,(R Z2885 u64 64)⟩,⟨⟨(R u28 Z533 28),Z3952,(R u28 Z533 28),(R u28 Z533 28)⟩,Z1454,Z2333,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z709,(R Z4025 u114 114),Z709,Z709⟩,(R u32 (R u28 Z1593 28) 32),Z2418,Z3446⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3758,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u6 Z1076 6),Z4129,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u7 Z1971 7),(R u117 (R u113 Z2738 113) 117)⟩,⟨⟨Z433,Z3900,Z433,Z433⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2181,(R u57 Z2925 57)⟩,⟨⟨Z599,Z3972,Z599,Z599⟩,Z1490,Z2356,(R Z3314 u96 96)⟩,⟨⟨(R u32 Z755 32),Z4044,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1701,Z2444,Z3531⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3791,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1120 7),(R (R Z4147 u114 114) u115 115),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2005,(R u117 Z2781 117)⟩,⟨⟨Z466,Z3918,Z466,Z466⟩,(R (R Z1373 u92 92) u123 123),Z2256,(R u57 Z3124 57)⟩,⟨⟨(R u6 Z638 6),Z3988,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1529 u96 96),Z2376,Z3339⟩,⟨⟨Z858,Z4062,Z858,Z858⟩,Z1754,Z2482,Z3615⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R Z2060 u100 100),(R Z2829 u53 53)⟩,⟨⟨Z504,Z3936,Z504,Z504⟩,(R u28 Z1390 28),Z2300,(R Z3208 u125 125)⟩,⟨⟨(R u70 Z674 70),Z4008,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1553,Z2393,Z3390⟩,⟨⟨Z919,Z4081,Z919,Z919⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2618 u49 49) u59 59),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z952,Z4087,Z952,Z952⟩,(R (R Z1900 u69 69) u97 97),Z2649⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3841,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1181 32),(R u57 Z2072 57),Z2840⟩,⟨⟨Z513,Z3941,Z513,Z513⟩,(R u28 Z1395 28),Z2311,Z3227⟩,⟨⟨Z686,Z4013,Z686,Z686⟩,Z1576,Z2399,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1034 117),(R Z4116 u114 114),(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u70 Z1946 70),Z2666⟩,⟨⟨(R u1 Z385 1),Z3878,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1235 57),(R (R Z2143 u44 44) u58 58),Z2896⟩,⟨⟨Z557,Z3959,Z557,Z557⟩,(R (R Z1476 u89 89) u125 125),Z2339,Z3291⟩,⟨⟨(R u71 Z723 71),Z4031,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 Z1611 32) u64 64),Z2424,Z3491⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3763,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1091 70),(R Z4134 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨Z443,Z3905,Z443,Z443⟩,Z1322,(R (R Z2195 u44 44) u59 59),Z3095⟩,⟨⟨Z613,Z3977,Z613,Z613⟩,(R u32 Z1497 32),Z2361,Z3319⟩,⟨⟨(R Z791 u96 96),Z4049,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1715,(R (R Z2460 u44 44) u64 64),Z3566⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3817,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1129 7),(R Z4154 u115 115),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z2022,Z2793⟩,⟨⟨Z474,Z3923,Z474,Z474⟩,(R u28 Z1379 28),Z2268,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3995,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1535 32),Z2381,Z3372⟩,⟨⟨Z882,Z4068,Z882,Z882⟩,(R (R (R Z1795 u97 97) u100 100) u115 115),Z2487,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R Z4103 u100 100),Z981,Z981⟩,(R u6 Z1915 6),Z2653⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3860,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1196,(R u57 Z2080 57),(R Z2857 u115 115)⟩,⟨⟨Z522,Z3945,Z522,Z522⟩,Z1440,(R Z2326 u125 125),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4017,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1582 u96 96),Z2410,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1057,Z4121,Z1057,Z1057⟩,(R u70 Z1951 70),(R (R (R Z2696 u100 100) u114 114) u115 115)⟩,⟨⟨(R u65 Z399 65),Z3882,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1274,Z2161,Z2906⟩,⟨⟨(R Z577 u92 92),Z3963,(R Z577 u92 92),(R Z577 u92 92)⟩,(R (R Z1480 u89 89) u125 125),Z2343,Z3296⟩,⟨⟨(R u71 Z730 71),(R Z4036 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u1 Z1653 1),Z2430,Z3501⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3780,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4139,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u71 Z1994 71),Z2767⟩,⟨⟨Z451,Z3909,Z451,Z451⟩,Z1336,(R (R Z2219 u105 105) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z622,Z3981,Z622,Z622⟩,Z1513,Z2366,Z3325⟩,⟨⟨(R u1 Z804 1),Z4054,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1744 u97 97) u114 114),Z2466,Z3581⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3825,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1144 71),Z4162,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2033,Z2811⟩,⟨⟨Z487,(R Z3927 u115 115),Z487,Z487⟩,(R u28 Z1383 28),(R Z2274 u100 100),Z3198⟩,⟨⟨Z656,Z3999,Z656,Z656⟩,(R u32 Z1541 32),Z2385,Z3378⟩,⟨⟨Z898,Z4073,Z898,Z898⟩,(R Z1820 u44 44),(R (R Z2563 u49 49) u58 58),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3708,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z998 u92 92),(R (R Z4107 u100 100) u115 115),(R Z998 u92 92),(R Z998 u92 92)⟩,(R u6 Z1923 6),Z2657⟩,⟨⟨Z368,Z3866,Z368,Z368⟩,(R u57 Z1220 57),Z2117,(R Z2881 u64 64)⟩,⟨⟨Z528,Z3949,Z528,Z528⟩,Z1451,Z2330,Z3246⟩,⟨⟨(R u7 Z703 7),Z4022,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 (R u28 Z1588 28) 32),Z2414,Z3441⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,⟨(R u6 Z1071 6),(R Z4125 u114 114),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u7 Z1965 7),(R u117 (R u113 Z2732 113) 117)⟩,⟨⟨Z425,Z3886,Z425,Z425⟩,Z1286,(R (R Z2168 u105 105) u122 122),Z2910⟩,⟨⟨Z586,(R Z3967 u115 115),Z586,Z586⟩,(R u32 Z1485 32),Z2351,Z3304⟩,⟨⟨Z746,Z4040,Z746,Z746⟩,Z1695,Z2434,Z3521⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3786,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1110,Z4144,Z1110,Z1110⟩,(R u71 Z2002 71),(R Z2776 u53 53)⟩,⟨⟨Z459,(R Z3915 u100 100),Z459,Z459⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),Z2252,(R u57 Z3112 57)⟩,⟨⟨(R Z630 u69 69),Z3985,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1525,Z2371,Z3333⟩,⟨⟨Z845,Z4059,Z845,Z845⟩,Z1749,Z2472,Z3595⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3829,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1153 71),Z4166,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2045,Z2815⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,(R u32 (R u28 Z1387 28) 32),Z2297,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),(R Z4003 u115 115),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1549,Z2389,Z3385⟩,⟨⟨Z911,(R Z4078 u100 100),Z911,Z911⟩,(R Z1824 u44 44),(R (R Z2615 u49 49) u59 59),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3716,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,(R Z4112 u100 100),Z1004,Z1004⟩,(R u70 Z1938 70),Z2661⟩,⟨⟨(R u1 Z377 1),Z3874,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1229 57),(R (R Z2138 u44 44) u58 58),Z2886⟩,⟨⟨(R u28 Z535 28),(R Z3955 u100 100),(R u28 Z535 28),(R u28 Z535 28)⟩,Z1456,Z2334,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),(R Z4026 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1595 32),Z2419,Z3456⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3759,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u6 Z1077 6),Z4130,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u7 Z1973 7),(R u117 (R u113 Z2739 113) 117)⟩,⟨⟨Z434,Z3901,Z434,Z434⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2188,(R u57 Z2928 57)⟩,⟨⟨(R Z601 u5 5),Z3973,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1491,Z2357,(R Z3315 u96 96)⟩,⟨⟨(R u32 Z758 32),Z4045,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1704,Z2450,Z3545⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3810,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1122 7),(R Z4149 u114 114),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2011,(R u117 Z2782 117)⟩,⟨⟨Z468,Z3919,Z468,Z468⟩,(R (R Z1374 u89 89) u123 123),Z2259,(R Z3129 u53 53)⟩,⟨⟨(R u6 Z641 6),(R Z3991 u100 100),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1530 u96 96),Z2377,Z3341⟩,⟨⟨Z860,Z4063,Z860,Z860⟩,Z1760,Z2483,Z3619⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,(R Z2062 u100 100),(R Z2832 u53 53)⟩,⟨⟨Z506,Z3937,Z506,Z506⟩,(R u28 Z1391 28),Z2301,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4009,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1571,Z2394,Z3410⟩,⟨⟨Z929,Z4082,Z929,Z929⟩,(R (R Z1876 u5 5) u53 53),(R Z2619 u59 59),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3670,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z963,Z4088,Z963,Z963⟩,Z1905,Z2650⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3854,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1186,(R u57 Z2074 57),Z2841⟩,⟨⟨Z516,Z3942,Z516,Z516⟩,(R u28 Z1399 28),Z2317,Z3231⟩,⟨⟨(R u7 Z688 7),Z4014,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1578,Z2401,Z3420⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1039 117),(R Z4117 u115 115),(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u70 Z1947 70),Z2667⟩,⟨⟨(R u1 Z386 1),Z3879,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1269,Z2154,Z2897⟩,⟨⟨Z562,Z3960,Z562,Z562⟩,(R (R Z1477 u89 89) u125 125),Z2340,Z3292⟩,⟨⟨(R u71 Z726 71),Z4032,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1644 1),Z2425,Z3495⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3775,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4136,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u71 Z1988 71),Z2764⟩,⟨⟨Z446,Z3906,Z446,Z446⟩,(R u28 Z1328 28),(R Z2196 u59 59),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z616,Z3978,Z616,Z616⟩,Z1499,Z2362,Z3320⟩,⟨⟨(R u1 Z795 1),(R Z4051 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1716,(R (R Z2461 u44 44) u64 64),Z3570⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3818,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1130 7),(R Z4155 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z2023,Z2794⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,(R u32 (R u28 Z1380 28) 32),(R Z2270 u100 100),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3996,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1536 32),Z2382,Z3373⟩,⟨⟨(R (R Z894 u81 81) u114 114),Z4069,(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,(R (R (R Z1796 u97 97) u100 100) u115 115),Z2554,Z3629⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3703,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z987,(R Z4104 u100 100),Z987,Z987⟩,(R u6 Z1918 6),Z2654⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3861,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,(R u57 Z2081 57),Z2859⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,Z1445,(R (R Z2327 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4018,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1583 u96 96),Z2411,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1063 6),Z4122,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1952,(R (R (R Z2697 u100 100) u114 114) u115 115)⟩,⟨⟨(R u65 Z405 65),Z3883,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1275,(R (R Z2164 u105 105) u122 122),Z2907⟩,⟨⟨(R Z578 u92 92),Z3964,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1481,Z2345,Z3298⟩,⟨⟨(R u71 Z732 71),Z4037,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1655 1),Z2431,Z3505⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3782,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),(R Z4140 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u71 Z1997 71),Z2768⟩,⟨⟨Z453,Z3910,Z453,Z453⟩,(R Z1348 u59 59),(R (R Z2220 u105 105) u123 123),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z625,Z3982,Z625,Z625⟩,Z1514,Z2367,Z3327⟩,⟨⟨(R u1 Z806 1),Z4055,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1745 u100 100) u114 114),Z2467,Z3589⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3826,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2034,Z2812⟩,⟨⟨Z490,(R Z3928 u115 115),Z490,Z490⟩,(R u28 Z1384 28),(R Z2275 u100 100),Z3199⟩,⟨⟨(R u70 Z661 70),Z4000,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1543 32),Z2386,Z3380⟩,⟨⟨Z902,Z4074,Z902,Z902⟩,(R Z1821 u44 44),(R (R Z2565 u49 49) u58 58),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1001 u92 92),(R Z4109 u100 100),(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R u6 Z1924 6),Z2658⟩,⟨⟨(R u1 Z370 1),Z3867,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),Z2122,(R Z2883 u64 64)⟩,⟨⟨Z529,Z3950,Z529,Z529⟩,Z1452,Z2331,Z3247⟩,⟨⟨(R u7 Z704 7),Z4023,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1589 32),Z2415,Z3443⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,⟨(R u6 Z1073 6),(R Z4126 u115 115),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u7 Z1967 7),(R u117 (R u113 Z2733 113) 117)⟩,⟨⟨Z428,Z3896,Z428,Z428⟩,(R Z1294 u58 58),(R Z2169 u122 122),Z2911⟩,⟨⟨Z590,(R Z3968 u115 115),Z590,Z590⟩,Z1487,Z2353,Z3307⟩,⟨⟨(R u32 Z749 32),(R Z4041 u114 114),(R u32 Z749 32),(R u32 Z749 32)⟩,Z1696,Z2435,Z3524⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3787,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1116 7),Z4145,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u71 Z2003 71),(R Z2777 u53 53)⟩,⟨⟨Z460,(R Z3916 u100 100),Z460,Z460⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),Z2253,(R u57 Z3117 57)⟩,⟨⟨Z633,Z3986,Z633,Z633⟩,Z1526,Z2372,Z3335⟩,⟨⟨Z849,Z4060,Z849,Z849⟩,Z1751,Z2473,Z3596⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3830,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1155 71),Z4167,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2051,Z2823⟩,⟨⟨Z501,Z3934,Z501,Z501⟩,(R u32 (R u28 Z1388 28) 32),Z2298,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),(R Z4004 u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1550,Z2390,Z3386⟩,⟨⟨Z913,Z4079,Z913,Z913⟩,(R Z1825 u44 44),(R (R Z2616 u49 49) u59 59),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3718,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1006,Z4113,Z1006,Z1006⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨(R u1 Z379 1),Z3875,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1231 57),(R (R Z2140 u44 44) u58 58),Z2890⟩,⟨⟨Z538,(R Z3956 u100 100),Z538,Z538⟩,Z1457,Z2335,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4028,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u28 Z1598 28) 32),Z2420,Z3467⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3760,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1079,Z4131,Z1079,Z1079⟩,(R u7 Z1974 7),(R u117 Z2742 117)⟩,⟨⟨Z437,Z3902,Z437,Z437⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R Z2191 u44 44) u59 59),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z602 u5 5),Z3974,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1492 32),Z2358,(R Z3316 u96 96)⟩,⟨⟨(R Z786 u96 96),Z4046,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1705,(R (R Z2456 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3811,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1124 7),(R Z4150 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z2016,(R u117 Z2783 117)⟩,⟨⟨Z469,Z3920,Z469,Z469⟩,(R u32 (R u28 Z1376 28) 32),Z2261,Z3158⟩,⟨⟨(R u6 Z642 6),(R Z3992 u100 100),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1531 u96 96),Z2378,Z3351⟩,⟨⟨Z863,(R Z4065 u100 100),Z863,Z863⟩,Z1763,Z2484,Z3620⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1172 32),(R Z2063 u100 100),(R u117 Z2834 117)⟩,⟨⟨Z507,Z3938,Z507,Z507⟩,(R u32 (R u28 Z1392 28) 32),Z2302,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z677 70),Z4010,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1572,Z2395,Z3412⟩,⟨⟨(R (R Z947 u81 81) u115 115),(R Z4083 u114 114),(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,(R u117 Z1881 117),(R (R Z2620 u49 49) u59 59),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3689,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z978,Z4089,Z978,Z978⟩,(R u6 Z1909 6),Z2651⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3858,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1190,(R u57 Z2076 57),(R u117 Z2846 117)⟩,⟨⟨Z519,Z3943,Z519,Z519⟩,Z1428,(R (R Z2323 u105 105) u125 125),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4015,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1579,Z2404,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1045 117),Z4119,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u70 Z1949 70),Z2691⟩,⟨⟨Z391,Z3880,Z391,Z391⟩,(R u28 Z1271 28),Z2156,Z2902⟩,⟨⟨(R Z574 u92 92),Z3961,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1478 u125 125),Z2341,Z3293⟩,⟨⟨(R u71 Z727 71),Z4033,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1647 1),Z2427,Z3498⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3776,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),Z4137,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u71 Z1991 71),Z2765⟩,⟨⟨Z448,Z3907,Z448,Z448⟩,(R u28 Z1330 28),Z2203,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z618,Z3979,Z618,Z618⟩,Z1500,Z2363,Z3321⟩,⟨⟨(R u1 Z798 1),Z4052,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R (R Z1742 u97 97) u100 100) u114 114),Z2462,Z3575⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3823,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1139 71),(R Z4156 u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z2025,(R Z2805 u114 114)⟩,⟨⟨Z481,(R Z3925 u114 114),Z481,Z481⟩,(R u32 (R u28 Z1381 28) 32),(R Z2271 u100 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3997,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1537 32),Z2383,Z3375⟩,⟨⟨(R (R Z895 u81 81) u114 114),(R Z4070 u114 114),(R (R Z895 u81 81) u114 114),(R (R Z895 u81 81) u114 114)⟩,Z1800,Z2560,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3706,Z35,Z35⟩,⟨Z990,(R Z4105 u100 100),Z990,Z990⟩,(R u6 Z1920 6),Z2655⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3862,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1210 u96 96),(R u57 Z2083 57),Z2862⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,Z1449,(R (R Z2328 u105 105) u125 125),(R Z3237 u59 59)⟩,⟨⟨(R u7 Z700 7),(R Z4020 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1584 u96 96),Z2412,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3742,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1067 6),Z4123,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1958,(R u117 (R u113 Z2727 113) 117)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3884,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1277,(R (R Z2166 u105 105) u122 122),Z2908⟩,⟨⟨(R Z579 u92 92),(R Z3965 u114 114),(R Z579 u92 92),(R Z579 u92 92)⟩,(R u32 Z1482 32),Z2346,Z3301⟩,⟨⟨Z735,Z4038,Z735,Z735⟩,(R Z1661 u49 49),Z2432,Z3517⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3783,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1103 70),(R Z4141 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u71 Z1999 71),Z2770⟩,⟨⟨Z454,Z3911,Z454,Z454⟩,Z1365,(R (R Z2222 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨⟨(R Z627 u69 69),Z3983,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1516,Z2368,Z3328⟩,⟨⟨(R u1 Z809 1),(R Z4056 u114 114),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1746,Z2469,Z3591⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3827,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z2035,Z2813⟩,⟨⟨Z493,Z3931,Z493,Z493⟩,(R u28 Z1385 28),Z2276,Z3200⟩,⟨⟨(R u70 Z664 70),(R Z4001 u114 114),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1544 32),Z2387,Z3382⟩,⟨⟨Z905,Z4075,Z905,Z905⟩,Z1822,(R Z2567 u58 58),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3712,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1002 u92 92),(R Z4110 u100 100),(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R u6 Z1925 6),Z2659⟩,⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),Z2124,(R Z2884 u64 64)⟩,⟨⟨Z532,Z3951,Z532,Z532⟩,Z1453,Z2332,Z3257⟩,⟨⟨(R u7 Z706 7),Z4024,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1590 32),Z2416,Z3445⟩⟩,⟨⟨⟨Z162,Z3757,Z162,Z162⟩,⟨(R u6 Z1074 6),Z4128,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u7 Z1968 7),(R u117 Z2736 117)⟩,⟨⟨Z431,Z3897,Z431,Z431⟩,Z1312,Z2170,(R u57 Z2924 57)⟩,⟨⟨Z596,Z3971,Z596,Z596⟩,Z1488,Z2354,(R Z3313 u96 96)⟩,⟨⟨Z752,(R Z4042 u115 115),Z752,Z752⟩,Z1699,Z2437,Z3530⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3789,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1118 7),Z4146,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u71 Z2004 71),(R Z2778 u53 53)⟩,⟨⟨Z463,Z3917,Z463,Z463⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),Z2255,(R u57 Z3118 57)⟩,⟨⟨(R u6 Z635 6),Z3987,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1528 u96 96),Z2374,Z3337⟩,⟨⟨Z854,Z4061,Z854,Z854⟩,Z1752,Z2477,Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3831,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1156 71),(R Z2059 u100 100),Z2824⟩,⟨⟨Z503,Z3935,Z503,Z503⟩,(R u28 Z1389 28),Z2299,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4007,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1552,Z2392,Z3388⟩,⟨⟨Z916,Z4080,Z916,Z916⟩,Z1852,(R Z2617 u49 49),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3719,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4114,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨(R u1 Z382 1),Z3876,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1232 57),(R (R Z2141 u44 44) u58 58),Z2891⟩,⟨⟨(R Z549 u44 44),Z3957,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1462,Z2336,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z720 71),Z4029,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 (R u28 Z1599 28) 32),Z2421,Z3481⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3761,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1086 70),Z4132,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u7 Z1976 7),(R u117 (R u113 Z2745 113) 117)⟩,⟨⟨Z440,Z3903,Z440,Z440⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2193 u44 44) u59 59),Z3052⟩,⟨⟨Z607,Z3975,Z607,Z607⟩,(R u32 Z1494 32),Z2359,Z3317⟩,⟨⟨(R Z789 u96 96),Z4047,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1707,(R (R Z2458 u44 44) u64 64),Z3550⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3813,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1126 7),(R Z4151 u114 114),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2017,(R u117 Z2787 117)⟩,⟨⟨Z472,Z3921,Z472,Z472⟩,(R u28 Z1377 28),Z2262,Z3168⟩,⟨⟨(R u6 Z644 6),Z3993,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1533 u96 96),Z2379,Z3352⟩,⟨⟨Z866,Z4066,Z866,Z866⟩,Z1768,Z2485,Z3621⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3839,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1176,(R u57 Z2067 57),(R u117 Z2835 117)⟩,⟨⟨Z510,Z3939,Z510,Z510⟩,(R u32 (R u28 Z1393 28) 32),Z2304,Z3211⟩,⟨⟨(R u70 Z679 70),Z4011,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1573,Z2396,Z3413⟩,⟨⟨(R (R Z950 u81 81) u115 115),(R Z4084 u115 115),(R (R Z950 u81 81) u115 115),(R (R Z950 u81 81) u115 115)⟩,(R u117 Z1886 117),Z2647,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464787 ok2464787)
