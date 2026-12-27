import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3260675) (lf 155653) (lf 155653)) (node (lf 56628540203047) (lf 15033171975) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956063) (lf 139103322218653)) (node (node (lf 647199) (lf 3244337) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (lf 97926090784102505085681668) (lf 6778806309)) (node (node (lf 12282224791) (lf 3391835) (lf 12282224791) (lf 12282224791)) (node (lf 3959840803) (lf 138552693194836) (lf 3959840803) (lf 3959840803)) (lf 1053955576194228418) (lf 1117020816129196200)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (lf 12953526441) (lf 12544200348022960848916) (lf 811059))) (node (node (node (lf 1597587) (lf 3293453) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 12080021521) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200686117039) (lf 69825364451359)) (node (node (lf 401425) (lf 3391803) (lf 401425) (lf 401425)) (node (lf 1433647) (lf 123157516910646) (lf 1433647) (lf 1433647)) (lf 8412670172895966150788) (lf 13208364209916567371846)) (node (node (lf 50029859676187) (lf 3260771) (lf 50029859676187) (lf 50029859676187)) (node (lf 846777897163456660) (lf 139653010145376) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 7584178221)) (node (node (lf 15100813469) (lf 12080685108) (lf 15100813469) (lf 15100813469)) (lf 35738222026797) (lf 8120967241) (lf 2089195))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 15301640209) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208974138999439392) (lf 53332690051153)) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 12483166266) (lf 12819226795) (lf 12819226795)) (lf 1646665) (lf 66527500755045)) (node (node (lf 2214830101) (lf 3285391) (lf 2214830101) (lf 2214830101)) (node (lf 101167352037526) (lf 16643981424) (lf 101167352037526) (lf 101167352037526)) (lf 14966972619) (lf 1957999)) (node (node (lf 11476983971) (lf 15301910628) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 999920078253801626) (lf 210015244632158))) (node (node (node (lf 1286289) (lf 3211559) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 102265856147496) (lf 32438613270563) (lf 32438613270563)) (lf 5033730115) (lf 1153045214564941984)) (node (node (lf 14295474325) (lf 3244363) (lf 14295474325) (lf 14295474325)) (node (lf 91882494649641645491191824) (lf 119860189937736) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 936859236700815496) (lf 66528037642281)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 123709085556937) (lf 140203773485287)) (node (node (lf 99517413499043) (lf 11274616839) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 68725718556749) (lf 141304358969537)))) (node (node (node (node (lf 548871) (lf 3449251) (lf 548871) (lf 548871)) (node (lf 96218610196643) (lf 15435874311) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705567) (lf 8265136760400524181660)) (node (node (lf 1433745) (lf 3391797) (lf 1433745) (lf 1433745)) (node (lf 368683) (lf 125356405981236) (lf 368683) (lf 368683)) (lf 117111478853827) (lf 15571132612)) (node (node (lf 10805764233) (lf 3277149) (lf 10805764233) (lf 10805764233)) (node (lf 33538930286613) (lf 126458467762266) (lf 33538930286613) (lf 33538930286613)) (lf 630859) (lf 7449960491)) (node (node (lf 14966841503) (lf 3506559) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 14295793812) (lf 206716307046456))) (node (node (node (lf 73733) (lf 3244303) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 12482723857) (lf 31338833174565) (lf 31338833174565)) (lf 140200551833775) (lf 17114603743)) (node (node (lf 1450129) (lf 3195197) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 12214730806) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3391845) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (lf 5302214727) (lf 8389484621)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 1794139) (lf 1925307))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 6510321745)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 62129454243913)) (node (node (lf 6241361941) (lf 3408241) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558581) (lf 139654620758136) (lf 35737953558581) (lf 35737953558581)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 55528088969251) (lf 15704563818) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 68725987057755) (lf 1720444884026638398))) (node (node (node (lf 1679493) (lf 3375401) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 119858042454056) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570617411) (lf 6913040483)) (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 128656283091016) (lf 106114751766697) (lf 106114751766697)) (lf 1044949476249731208) (lf 128108608659657)) (node (node (lf 6375612447) (lf 3506553) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 6107603027) (lf 140203773452463)) (node (node (lf 125905692598437) (lf 12214255623) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401632412) (lf 105181121531399715324264476) (lf 141304224555201)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178761) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 1106032) (lf 127005338443943) (lf 127005338443943)) (lf 96114251527134608856825886) (lf 9298167940976408625308)) (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 499757) (lf 136351522422836) (lf 499757) (lf 499757)) (lf 125908377182403) (lf 15369535652)) (node (node (lf 12416458901) (lf 3342687) (lf 12416458901) (lf 12416458901)) (node (lf 11363446580124630417428) (lf 138553095848026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 61030076801099)) (node (node (lf 53330676293663) (lf 1089543) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051498) (lf 1818822) (lf 17181909176))) (node (node (node (lf 1122437) (lf 3490067) (lf 1122437) (lf 1122437)) (node (lf 31339370061861) (lf 13422362641) (lf 31339370061861) (lf 31339370061861)) (lf 9371810785588751483038) (lf 14967070927)) (node (node (lf 1812111379) (lf 3277119) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 131407143297191)) (node (node (lf 102814874558611) (lf 3408231) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437233557518980268054) (lf 15435956326) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731143) (lf 7584129069)) (node (node (lf 6644080675) (lf 13422862408) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 52232909905947) (lf 8389369917))) (node (node (node (lf 237585) (lf 3277089) (lf 237585) (lf 237585)) (node (lf 128104447385737) (lf 16643981329) (lf 128104447385737) (lf 128104447385737)) (lf 7121298999747529801888) (lf 141302345490653)) (node (node (lf 10182836931262867980292) (lf 3211591) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 62125695688745) (lf 125357211287616) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 57731273269289)) (node (node (lf 12684861595) (lf 3539313) (lf 12684861595) (lf 12684861595)) (lf 66524816023607) (lf 62128917192783) (lf 69826438324327)) (node (node (lf 55528894308389) (lf 16644087928) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 51133398294557) (lf 17114718431))) (node (node (node (lf 918828892453732484) (lf 3522857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 128654135607336) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 7181492323)) (node (node (lf 12282159251) (lf 3277139) (lf 12282159251) (lf 12282159251)) (node (lf 864788446778294416) (lf 139651399532616) (lf 864788446778294416) (lf 864788446778294416)) (lf 58829979639883) (lf 128108608430249)) (node (node (lf 4228112407) (lf 3375485) (lf 4228112407) (lf 4228112407)) (lf 136901614297257) (lf 6107586579) (lf 1144045712428351662)) (node (node (lf 8412490009117514285188) (lf 12885426183) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244535) (lf 123709890977949) (lf 9482770506747171569856)))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 16912539772) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117051) (lf 53332690034719)) (node (node (lf 927837191354318982) (lf 3522871) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 105565330604086) (lf 11879686309) (lf 11879686309)) (lf 125908377247941) (lf 57731273482279)) (node (node (lf 101165137297544) (lf 3514795) (lf 101165137297544) (lf 101165137297544)) (node (lf 103366442524836) (lf 128657893703776) (lf 103366442524836) (lf 103366442524836)) (lf 14832771277) (lf 130857655943338)) (node (node (lf 12953329823) (lf 1187973) (lf 12953329823) (lf 12953329823)) (lf 11584834533905444192282) (lf 14899789974) (lf 2089213))) (node (node (node (lf 73735) (lf 3277077) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 14630469649) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568176) (lf 17114587295)) (node (node (lf 5570224147) (lf 3408193) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 13893165251) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3391851) (lf 2214830107) (lf 2214830107)) (node (lf 101717107859607) (lf 15704391786) (lf 101717107859607) (lf 101717107859607)) (lf 14027448519) (lf 8389435437)) (node (node (lf 6644129827) (lf 14630821978) (lf 6644129827) (lf 6644129827)) (lf 68723839311901) (lf 12765561280206010400794) (lf 141304224522429))) (node (node (node (lf 368669) (lf 3195173) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 17046683665) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 141302345490593)) (node (node (lf 14295408787) (lf 3424585) (lf 14295408787) (lf 14295408787)) (node (lf 62126769446957) (lf 136352327729216) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147913) (lf 66527500738633)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (lf 66524279119913) (lf 101553901283135817486237712) (lf 69826438324271)) (node (node (lf 88255274414894044026257412) (lf 17046741118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472885) (lf 68725987057749) (lf 141304359002361))) (node (node (node (lf 253959) (lf 3260715) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 139649252048936) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 7181459491)) (node (node (lf 1499287) (lf 3178841) (lf 1499287) (lf 1499287)) (node (lf 3557187603) (lf 126458065109076) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 136904835670185)) (node (node (lf 10805829783) (lf 3473789) (lf 10805829783) (lf 10805829783)) (lf 136902151184565) (lf 51132995624981) (lf 62129856913489)) (node (node (lf 30239724216359) (lf 14227767303) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211759) (lf 123709890928845) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3326211) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 15033491552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 34638576148511) (lf 139103053717709)) (node (node (lf 647215) (lf 3260721) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 116560312827956) (lf 3288703019) (lf 3288703019)) (lf 97926681079912863791333380) (lf 7047258149)) (node (node (lf 10805764245) (lf 3440987) (lf 10805764245) (lf 10805764245)) (node (lf 3959840787) (lf 139652204838996) (lf 3959840787) (lf 3959840787)) (lf 1053962173398221003) (lf 1117020815994978472)) (node (node (lf 14966579355) (lf 3408255) (lf 14966579355) (lf 14966579355)) (lf 136902151184553) (lf 121510330671253) (lf 679987))) (node (node (node (lf 1597603) (lf 3326221) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 12080783412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 12913153249393756454942)) (node (node (lf 663569) (lf 3440955) (lf 663569) (lf 663569)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 13208364209916567371814)) (node (node (lf 32437539397651) (lf 3309923) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 126459138850916) (lf 1499191) (lf 1499191)) (lf 5436465223) (lf 8389484645)) (node (node (lf 123708011454621) (lf 12214255621) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 189124053827668) (lf 2089179))) (node (node (node (lf 1237127) (lf 3277079) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 15302008932) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421881) (lf 53332690051105)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 4899528773) (lf 57731273498697)) (node (node (lf 4093911069) (lf 3309935) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552431766) (lf 16912449648) (lf 855785096552431766) (lf 855785096552431766)) (lf 16040714443) (lf 62129856929895)) (node (node (lf 93469629776035) (lf 15435874309) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 1810525) (lf 210015244632126))) (node (node (node (lf 1417361) (lf 3227943) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 105564391079976) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 9445746397716005126304)) (node (node (lf 14295670933) (lf 3342667) (lf 14295670933) (lf 14295670933)) (node (lf 91882494649641645356941328) (lf 123158724870216) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8560226109437932765320) (lf 62129453998121)) (node (node (lf 2214846491) (lf 3424633) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 941365585509941392) (lf 131407411994831)) (node (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 68725718556701) (lf 141304358772929)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 15704342535) (lf 100616656707747) (lf 100616656707747)) (lf 69823216672815) (lf 9298167940976811344028)) (node (node (lf 1695889) (lf 3424565) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 126455917625396) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 15571132580)) (node (node (lf 12416458903) (lf 3342685) (lf 12416458903) (lf 12416458903)) (node (lf 31339638464533) (lf 128657491050586) (lf 31339638464533) (lf 31339638464533)) (lf 663629) (lf 7181459531)) (node (node (lf 8191210140627843104918) (lf 3539327) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 120960574849172) (lf 141303956185273))) (node (node (node (lf 172037) (lf 3260687) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 12483436602) (lf 22542605918217) (lf 22542605918217)) (lf 140200551833759) (lf 15101321375)) (node (node (lf 1712273) (lf 3277117) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (lf 12027628456416746422278) (lf 131407277777095)) (node (node (lf 50031738707987) (lf 3424613) (lf 50031738707987) (lf 50031738707987)) (node (lf 93694038668630720082395158) (lf 138553766936676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6375989323) (lf 8389484589)) (node (node (lf 2617548835) (lf 12885426181) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 52233044189211) (lf 1794235))) (node (node (node (lf 9740205138888510980100) (lf 3277083) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128104447402121) (lf 15704662122) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728441) (lf 6510321697)) (node (node (lf 29139004465171) (lf 3227973) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651750) (lf 116561118134336) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7047028745) (lf 62129454243881)) (node (node (lf 6241624093) (lf 3441009) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813353) (lf 139654889193596) (lf 31339772813353) (lf 31339772813353)) (lf 1712209) (lf 62129856897071)) (node (node (lf 55528894275619) (lf 917509) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 53332555816989) (lf 1720444884026638398))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 123156577386536) (lf 96218878664867) (lf 96218878664867)) (lf 6644392003) (lf 7181475939)) (node (node (lf 1252017190627065862) (lf 3342673) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 797232803100295312) (lf 13422690376) (lf 797232803100295312) (lf 797232803100295312)) (lf 1663051) (lf 128108608659625)) (node (node (lf 2080595991) (lf 3539321) (lf 2080595991) (lf 2080595991)) (lf 12953526455) (lf 5704933443) (lf 1144045712696983758)) (node (node (lf 125906229469349) (lf 12214919222) (lf 125906229469349) (lf 125906229469349)) (lf 9298010295745849426076) (lf 123709890978005) (lf 141303956119745)))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 16643981319) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405495) (lf 1826911)) (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 138550545711156) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 127558718357668)) (node (node (lf 828750302433935496) (lf 3375457) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11363464594523139899412) (lf 139652607492186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 61030076801067)) (node (node (lf 53330676293661) (lf 139269) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455804051482) (lf 1818774) (lf 16712007864))) (node (node (node (lf 1220741) (lf 3178773) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 13422960712) (lf 57727649128485) (lf 57727649128485)) (lf 9371806279240076607646) (lf 17114587355)) (node (node (lf 3422724115) (lf 3309887) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (lf 13893181639) (lf 130857454854342)) (node (node (lf 837756402579759250) (lf 3424615) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11437260579666835849238) (lf 136354877866086) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449862223) (lf 8389533773)) (node (node (lf 2886000675) (lf 14227767301) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 12765570287955625001034) (lf 208915598639164))) (node (node (node (lf 368657) (lf 3293473) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 16644186232) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595545776) (lf 123710025212065)) (node (node (lf 10182981046450943836164) (lf 3227975) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 62126769446959) (lf 126456722931776) (lf 62126769446959) (lf 62126769446959)) (lf 110514274869385) (lf 66528037642341)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (lf 66524279136297) (lf 62128917192781) (lf 61030076833871)) (node (node (lf 55528894341157) (lf 16912449541) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 68725718605901) (lf 17114718399))) (node (node (node (lf 253969) (lf 3162411) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 11275206696) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 6913024067)) (node (node (lf 1237139) (lf 3375445) (lf 1237139) (lf 1237139)) (node (lf 3691421747) (lf 119860995244116) (lf 3691421747) (lf 3691421747)) (lf 58829979607107) (lf 136904835899593)) (node (node (lf 6375596055) (lf 3391869) (lf 6375596055) (lf 6375596055)) (lf 16711622839) (lf 12470404363979179180050) (lf 7584211049)) (node (node (lf 1368103) (lf 12886007872) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 121510733455565) (lf 1157564759124213952)))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 17046683655) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372719) (lf 69825498701903)) (node (node (lf 1187857) (lf 3178809) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 109963377180726) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 61029942616103)) (node (node (lf 101165808402568) (lf 3162467) (lf 101165808402568) (lf 101165808402568)) (node (lf 103366442524820) (lf 15033303136) (lf 103366442524820) (lf 103366442524820)) (lf 14832738501) (lf 7584178277)) (node (node (lf 15100813471) (lf 11274616837) (lf 15100813471) (lf 15100813471)) (lf 855787295844155546) (lf 6510256201) (lf 2072811))) (node (node (node (lf 188423) (lf 3293461) (lf 188423) (lf 188423)) (node (lf 89464347790445215167578120) (lf 14630920282) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238779568160) (lf 9371954918371161129118)) (node (node (lf 3422773267) (lf 3440961) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (lf 15503777987) (lf 130857387475110)) (node (node (lf 1946378261) (lf 3178861) (lf 1946378261) (lf 1946378261)) (node (lf 105015642742935) (lf 136355146301546) (lf 105015642742935) (lf 105015642742935)) (lf 14966989007) (lf 13429734147099646853164)) (node (node (lf 87650737709102135901454371) (lf 15033171973) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 12765570287405265141786) (lf 140754468700348))) (node (node (node (lf 630813) (lf 3227941) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 17046839422) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602263833815416992) (lf 141302345474209)) (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446953) (lf 138551351017536) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 66527500738601)) (node (node (lf 12684861589) (lf 3539315) (lf 12684861589) (lf 12684861589)) (lf 66524816023593) (lf 114912858317001) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 139271) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472877) (lf 53332555767837) (lf 141304359002337))) (node (node (node (lf 385031) (lf 3309867) (lf 385031) (lf 385031)) (node (lf 1053937981860438178) (lf 100067638165556) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 106993846205060452603936802)) (node (node (lf 100615985488019) (lf 3277145) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 128657088397396) (lf 3959873587) (lf 3959873587)) (lf 129206375243971) (lf 1117020816129425608)) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (lf 12416622761) (lf 46734814781461) (lf 7584161841)) (node (node (lf 56628003282983) (lf 14228185172) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211743) (lf 139103322218709) (lf 3195139))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 15301640199) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705591) (lf 139103053717661)) (node (node (lf 9961593105864873607174) (lf 3309873) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 119858847760436) (lf 3020251173) (lf 3020251173)) (lf 97926681115943859833552900) (lf 13134550210374361710628)) (node (node (lf 10134659209) (lf 3490139) (lf 10134659209) (lf 10134659209)) (node (lf 1482805) (lf 123159932829786) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 1925227)) (node (node (lf 12819095703) (lf 3441023) (lf 12819095703) (lf 12819095703)) (lf 16711688377) (lf 14765695172) (lf 203416228479026))) (node (node (node (lf 873787397950718084) (lf 3162383) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 12214255633) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 15101321435)) (node (node (lf 1187977) (lf 3506491) (lf 1187977) (lf 1187977)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (lf 43435608825923) (lf 13208337187768711561254)) (node (node (lf 50029725442067) (lf 3342691) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638441930775) (lf 128658162139236) (lf 34638441930775) (lf 34638441930775)) (lf 6376005711) (lf 7181475917)) (node (node (lf 15101075617) (lf 12214902838) (lf 15101075617) (lf 15101075617)) (lf 68723839311931) (lf 189124053729352) (lf 2089147))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 15435874321) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744829) (lf 6510338129)) (node (node (lf 10403111059) (lf 3424579) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 40136939708425) (lf 57731273498665)) (node (node (lf 6241394717) (lf 3342703) (lf 6241394717) (lf 6241394717)) (node (lf 104465886920854) (lf 17046683760) (lf 104465886920854) (lf 104465886920854)) (lf 14966972615) (lf 69826572574827)) (node (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 53332555817045) (lf 210015244501054))) (node (node (node (lf 1679505) (lf 3309863) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 109962437656616) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 1153045214564843680)) (node (node (lf 117110136348821) (lf 3490127) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 125357748158536) (lf 106114751783085) (lf 106114751783085)) (lf 1044945627757707400) (lf 66527500509225)) (node (node (lf 2214846487) (lf 3449251) (lf 2214846487) (lf 2214846487)) (lf 12416639157) (lf 1008921229322190992) (lf 131407411994799)) (node (node (lf 125906229436579) (lf 12080021511) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 105180088500219139439820828) (lf 141304224751841)))) (node (node (node (node (lf 548883) (lf 3547567) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 15704580202) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 9298167940976811278492)) (node (node (lf 1302663) (lf 3473717) (lf 1302663) (lf 1302663)) (node (lf 401453) (lf 128654940913716) (lf 401453) (lf 401453)) (lf 117111747289283) (lf 127558718357668)) (node (node (lf 12416376969) (lf 3211615) (lf 12416376969) (lf 12416376969)) (node (lf 11363464596172608782372) (lf 14630649946) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 630853) (lf 7181459499)) (node (node (lf 1318945) (lf 57349) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 120960574849172) (lf 17181909224))) (node (node (node (lf 303109) (lf 3293455) (lf 303109) (lf 303109)) (node (lf 57727112241189) (lf 12885426193) (lf 57727112241189) (lf 57727112241189)) (lf 9371810785588751548590) (lf 140202833862863)) (node (node (lf 1204243) (lf 3309885) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 138550679928886) (lf 4228243499) (lf 4228243499)) (lf 12027736542807803314182) (lf 131407277777063)) (node (node (lf 10404224882845128286226) (lf 3457381) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 139653278580836) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449731147) (lf 8389533797)) (node (node (lf 2885984291) (lf 12885991488) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 51133398278171) (lf 1144052859522465978))) (node (node (node (lf 13490266249) (lf 3178785) (lf 13490266249) (lf 13490266249)) (node (lf 128104984289445) (lf 917521) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728417) (lf 12986944728738600452128)) (node (node (lf 46732801122323) (lf 3342661) (lf 46732801122323) (lf 46732801122323)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (lf 99135754491495030974873608) (lf 66527500755017)) (node (node (lf 10805813403) (lf 3457393) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 53331750412365) (lf 69826572574799)) (node (node (lf 29140078370853) (lf 1089648) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 51133398294605) (lf 17249067231))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 125355600674856) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 6778806339)) (node (node (lf 1252030384766599174) (lf 3162451) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 864788446912544912) (lf 136352864600136) (lf 864788446912544912) (lf 864788446912544912)) (lf 50032947060803) (lf 136904835915977)) (node (node (lf 4228112411) (lf 3187075) (lf 4228112411) (lf 4228112411)) (lf 136902151184567) (lf 5704933395) (lf 1144045712696983726)) (node (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 123709890977997) (lf 1157564759124410592)))) (node (node (node (node (lf 1335429) (lf 3227913) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 16644104312) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405487) (lf 53332690034767)) (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 139650057355316) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 1892455)) (node (node (lf 87970997764232) (lf 3408225) (lf 87970997764232) (lf 87970997764232)) (node (lf 11363464596172608667668) (lf 125359358771296) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 58830516477995)) (node (node (lf 10625612834976808796176) (lf 1187845) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 11584834534455803985946) (lf 1622166) (lf 140754200363192))) (node (node (node (lf 1351813) (lf 3195157) (lf 1351813) (lf 1351813)) (node (lf 57728185999397) (lf 14227767313) (lf 57728185999397) (lf 57728185999397)) (lf 1581121) (lf 14967070879)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (lf 127007486189767) (lf 130857454854310)) (node (node (lf 981871590655615122) (lf 3457383) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579116744491030) (lf 138553901154406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 100949364644900102929465414) (lf 8389533741)) (node (node (lf 3422871587) (lf 14228168788) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 12765570287955625000986) (lf 17249050845))) (node (node (node (lf 630801) (lf 3457315) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 16912449553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 141302345490641)) (node (node (lf 10537312403) (lf 3342663) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 128655746220096) (lf 35737416605737) (lf 35737416605737)) (lf 128107132035271) (lf 62129454227529)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 62128917192777) (lf 61030076833839)) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 68725718605853) (lf 17114587327))) (node (node (node (lf 385041) (lf 3195179) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 136350717116456) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 6913024035)) (node (node (lf 12282224791) (lf 3391829) (lf 12282224791) (lf 12282224791)) (node (lf 3959857203) (lf 123159530176596) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 6375858207) (lf 3416479) (lf 6375858207) (lf 6375858207)) (lf 106115288703145) (lf 1744981) (lf 7584211025)) (node (node (lf 30239321546787) (lf 13422362631) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244511) (lf 139103053766869) (lf 1157564758855778496)))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 11274616849) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691372703) (lf 69825498701855)) (node (node (lf 139273) (lf 3211577) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 116560447045686) (lf 12684992677) (lf 12684992677)) (lf 8412634141899923931268) (lf 61029808365607)) (node (node (lf 101165808386184) (lf 3195235) (lf 101165808386184) (lf 101165808386184)) (node (lf 101167217803412) (lf 136354475212896) (lf 101167217803412) (lf 101167217803412)) (lf 990906280989769924) (lf 8389533803)) (node (node (lf 123708011454623) (lf 11275378728) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 8120967253) (lf 2072795))) (node (node (node (lf 319495) (lf 3162391) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 15033171985) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779502624) (lf 1843297)) (node (node (lf 5570256915) (lf 3473729) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 15503843527) (lf 1908841)) (node (node (lf 4093878299) (lf 3309933) (lf 4093878299) (lf 4093878299)) (node (lf 104465954168998) (lf 138554169589866) (lf 104465954168998) (lf 104465954168998)) (lf 16040730831) (lf 13429788193594112835628)) (node (node (lf 11208532131) (lf 15033475168) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 14967087323) (lf 2089087))) (node (node (node (lf 630829) (lf 3309861) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 98967321215016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 1153045214564942032)) (node (node (lf 117110136283283) (lf 3162443) (lf 117110136283283) (lf 117110136283283)) (node (lf 91880723694654925561987088) (lf 139650862661696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595131529) (lf 57731139051561)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (lf 11511308769138242404404) (lf 123709085573325) (lf 69826438291503)) (node (node (lf 99517145063587) (lf 1187847) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 68725987057741) (lf 141304359002305))) (node (node (node (lf 647175) (lf 3178801) (lf 647175) (lf 647175)) (node (lf 1053944579064430763) (lf 102266661453876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042054213) (lf 1876069)) (node (node (lf 10671546515) (lf 3293529) (lf 10671546515) (lf 10671546515)) (node (lf 3691405347) (lf 14227996756) (lf 3691405347) (lf 3691405347)) (lf 129207314784459) (lf 1117020816129425576)) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (lf 136901614280873) (lf 6241820693) (lf 13577312605488242360368)) (node (node (lf 56628540153895) (lf 14630469639) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956087) (lf 123709890928797) (lf 3219847))))) (node (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 88859811120685952352403462) (lf 15301927012) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705583) (lf 9298167940976811344076)) (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 123157382692916) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 128108474179749)) (node (node (lf 12416376981) (lf 3178845) (lf 12416376981) (lf 12416376981)) (node (lf 29140480991253) (lf 125358956118106) (lf 29140480991253) (lf 29140480991253)) (lf 5436448843) (lf 7449960523)) (node (node (lf 14966579351) (lf 3473791) (lf 14966579351) (lf 14966579351)) (lf 16711622825) (lf 14765695124) (lf 2039929))) (node (node (node (lf 1089541) (lf 3211535) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 12215001142) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 15101321423)) (node (node (lf 1319057) (lf 3522875) (lf 1319057) (lf 1319057)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 13208364209916567142438)) (node (node (lf 50031738724379) (lf 3375461) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 15301738596) (lf 34638307680295) (lf 34638307680295)) (lf 7449747535) (lf 7181475885)) (node (node (lf 8265006124671624773776) (lf 12482723845) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504365) (lf 1549304248956256328) (lf 1925339))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 15436226662) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744801) (lf 6510338081)) (node (node (lf 84672462880915) (lf 3178821) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 5436416071) (lf 66528037642343)) (node (node (lf 4093878293) (lf 3375473) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 138555109113976) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 29139809902627) (lf 15704342533) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 53332555817037) (lf 1720444884026638398))) (node (node (node (lf 1286277) (lf 3326247) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 116559507521576) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 1153045214430625952)) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 126457259802696) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249747592) (lf 136904835916005)) (node (node (lf 4228128799) (lf 3473785) (lf 4228128799) (lf 4228128799)) (lf 136901614297269) (lf 1008921229187940496) (lf 140203773452495)) (node (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 105181121517887267174711324) (lf 141304224751809)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 917511) (lf 100617059377319) (lf 100617059377319)) (lf 96111964126363120197550110) (lf 9298154428528259072156)) (node (node (lf 1433735) (lf 3522869) (lf 1433735) (lf 1433735)) (node (lf 368677) (lf 12080513076) (lf 368677) (lf 368677)) (lf 125907840311491) (lf 127558718357668)) (node (node (lf 10805747849) (lf 3318163) (lf 10805747849) (lf 10805747849)) (node (lf 11363464596172608782356) (lf 136354072559706) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 761933) (lf 7181262891)) (node (node (lf 35736342749213) (lf 1105925) (lf 35736342749213) (lf 35736342749213)) (lf 34638576115739) (lf 14966907031) (lf 140754200363192))) (node (node (node (lf 565253) (lf 3326223) (lf 565253) (lf 565253)) (node (lf 31339370061863) (lf 12886089792) (lf 31339370061863) (lf 31339370061863)) (lf 9371810785588751548574) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3211583) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 139650191573046) (lf 7449468971) (lf 7449468971)) (lf 13490512067) (lf 128108608413863)) (node (node (lf 10404368998033204142098) (lf 3359079) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989319) (lf 7584129101)) (node (node (lf 3422855203) (lf 13422362629) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 51133398212635) (lf 2072701))) (node (node (node (lf 7379454313395251101828) (lf 3211553) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 1187952) (lf 128105521160357) (lf 128105521160357)) (lf 141300197630113) (lf 123710025212113)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 123158187999296) (lf 35737416622121) (lf 35737416622121)) (lf 114912455614661) (lf 66527500754985)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (lf 35737953558569) (lf 62127843434569) (lf 69826572574767)) (node (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 68725718605909) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 126455112319016) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 6778806307)) (node (node (lf 10671546515) (lf 3227987) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912512144) (lf 138551887888456) (lf 864788446912512144) (lf 864788446912512144)) (lf 58829979623499) (lf 136904835915945)) (node (node (lf 6375596059) (lf 3219847) (lf 6375596059) (lf 6375596059)) (lf 12416639145) (lf 6107586627) (lf 1144045712696787118)) (node (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 139103322218715) (lf 1157564759124410560)))) (node (node (node (node (lf 1597573) (lf 3293449) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 16912449543) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 69825498701915)) (node (node (lf 1695919) (lf 3473719) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 102266795671606) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 61029942616163)) (node (node (lf 101165808402580) (lf 3490145) (lf 101165808402580) (lf 101165808402580)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 13355938164155175485482)) (node (node (lf 10625756950164884652048) (lf 1089553) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11584825526706189451290) (lf 14899789974) (lf 140754200363192))) (node (node (node (lf 1613957) (lf 3227925) (lf 1613957) (lf 1613957)) (node (lf 89462576903014139050622984) (lf 14228267092) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356228145) (lf 17114587343)) (node (node (lf 1812127763) (lf 3375425) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 15503794375) (lf 127558852591782)) (node (node (lf 1286173) (lf 3539303) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (lf 14027448523) (lf 8389435469)) (node (node (lf 6644097059) (lf 14630469637) (lf 6644097059) (lf 6644097059)) (lf 68723839311917) (lf 12765570287955624935450) (lf 17249050813))) (node (node (node (lf 237573) (lf 3178789) (lf 237573) (lf 237573)) (node (lf 8560118009301034123428) (lf 16912621692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 123710025113761)) (node (node (lf 12147925139) (lf 3408201) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672361) (lf 12885819456) (lf 62125695672361) (lf 62125695672361)) (lf 114912455614601) (lf 62129454227497)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 101553310987325458780586000) (lf 69826438324303)) (node (node (lf 88255274378863047984037892) (lf 17046683653) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 53332555767885) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3244331) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 138549740404776) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 7181459523)) (node (node (lf 1302679) (lf 3424597) (lf 1302679) (lf 1302679)) (node (lf 3557187619) (lf 125358553464916) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 10805829787) (lf 3441021) (lf 10805829787) (lf 10805829787)) (lf 12953526453) (lf 5704933397) (lf 7584210993)) (node (node (lf 56627600613411) (lf 13422878792) (lf 56627600613411) (lf 56627600613411)) (lf 69823350956091) (lf 121510733455517) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3260685) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 11275477032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117047) (lf 69825364451407)) (node (node (lf 270353) (lf 3359035) (lf 270353) (lf 270353)) (node (lf 846773498580123812) (lf 119858981978166) (lf 846773498580123812) (lf 846773498580123812)) (lf 8412670170696942895236) (lf 56631493189671)) (node (node (lf 1269787) (lf 3228003) (lf 1269787) (lf 1269787)) (node (lf 103366241058964) (lf 138553498501216) (lf 103366241058964) (lf 103366241058964)) (lf 1695823) (lf 7584178253)) (node (node (lf 12953329821) (lf 12080021509) (lf 12953329821) (lf 12953329821)) (lf 35738222026805) (lf 8120868937) (lf 2072763))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 15033573472) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238511067168) (lf 6510338141)) (node (node (lf 82814444134824463330082835) (lf 3506497) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 8486430125394151096454) (lf 62129454243941)) (node (node (lf 6241361947) (lf 3342701) (lf 6241361947) (lf 6241361947)) (node (lf 104465954168982) (lf 139653681234026) (lf 104465954168982) (lf 104465954168982)) (lf 13893198023) (lf 13429788190295175299116)) (node (node (lf 11476967587) (lf 15301640197) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 14967070923) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3162407) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 100066832859176) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 1013431976714698912)) (node (node (lf 12147990677) (lf 3195211) (lf 12147990677) (lf 12147990677)) (node (lf 91882494582086001678942224) (lf 116561655005256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1044949476249747652) (lf 66528037642313)) (node (node (lf 14832607389) (lf 3375481) (lf 14832607389) (lf 14832607389)) (lf 11511308765289750364200) (lf 123709085573321) (lf 110620845065368920025317422)) (node (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 68725987057693) (lf 141304358969569))) (node (node (node (lf 385055) (lf 3211569) (lf 385055) (lf 385055)) (node (lf 1053944578930204834) (lf 105565196386356) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042086981) (lf 7047258211)) (node (node (lf 12282159251) (lf 3359067) (lf 12282159251) (lf 12282159251)) (node (lf 3691405331) (lf 136353669906516) (lf 3691405331) (lf 3691405331)) (lf 129207314768067) (lf 1049465172316979368)) (node (node (lf 10671579287) (lf 3359103) (lf 10671579287) (lf 10671579287)) (lf 16711622837) (lf 5704818709) (lf 811091)) (node (node (lf 56628540137507) (lf 14630838362) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956079) (lf 139103322218701) (lf 3227907))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fd61fe87c480af0dfc3c9879101d226544c7802700ae26ac5fa89a318b62f5c22381f3023621b4125804e97eb0dfc3c889cb0fc2275c3f589bb0f2630cc5fa89b30b3626bc63b886c97eb0dfc3c889cb0fc2275c0748995131e009c0718bf519c530ce35e86f50dde33844df89c3065219a43a38c331801015e1bf87930f2203a44ca8001131a10d466389a301da316c5eb883d07de07cc3fc884d10da26bc656805718cb275c5e48ce518c932b61bf87910fca2f2c632c9bb1877166c4d9486d8d7a1bcc3768cad18c9015e3de84350d7a015c4c9802d005230ec4cd823d10da202445d89cb0fe60b6c31e843f02ca065a66fccdf1385331e21a837f0f261af40748995005a00a443489d7179226ec67289b30b3626bc63a8c770de61bb4663899a99cb0dfc5e480e30b26045c2c3863902b2069a5e5c37f0f22038c5e5858699c7013c08c4ce18d7a1bd437789bf13863004644c747125a1f0c405898690d30ff435e80e9132a263c0168029004e30ec4cd89cb05b60904434886d101e20244bf88bb191210fc027818d0235331e11e8cad938632b44df4c3b8d7a1bd437789bf138630046638c3a99bf30044df4cdd810a103c458c82b128222c266dc1f30d4d22a64b788a897d71b3c3728bea99b30e941c94ca18a4a328266bc80d12d52fae5f589c2905f0f0c18c4805810a20144174cd587560e4a669cc99136d334623784be97eb164c2ca85450946184c25b8bf51385333e3ad87c0999b0bcc1884ccb86ce1e4a656ccad180132463c4895f101e25fc61d4871901a21c25fac7470f8225fc4c2880f101221a44998bf5134632443538c650d961e4c1c1899a97eb0db45fa879303e63192664c96510d9331e6068926998b0624162843099870c54660cb790f6532fe4bf880f124e1a1265ec61b0f913006017802d180132ee20f8c2c96f32de44454cb98e8e32de33486a0996b19a43524cb38cd21d1c35f86a29963104c19f4caf84261ad2656cc9710d532ae25b86b299531f046068912994f0b1404c4ca586ce1e42651cc9d1171328629387c098cb00b401486bd0df2319264fc3790f2132764ba888898ff31fc3e04c9b8aaa272a64cc6250b25325e4ba8928992b0f643dd4c93971221a2648c595096e270c0fe899b18ee323e1c18792991b2dc43a38c10991731e43c44c8998761f144e18613190f12dc2cb46a98ea21aa2642c4930b09320e4488981116d31de0f98bd518ed3206404896298ff303c5b84c7d90fa21164b6884498f71f3c2c94c7992c6259445d4c7793861be40fe899a98eb1be460a4c738f8a14cc3e14c71810a04bc413884792de211a637c6bd005a00a412082db139531a6634888689f313e423a4c6d981e1f12635c74d0f8131a6407897f0f89319e18b869098cb08f44cd4c6383d6318637b868a98bf259c5d986a298bb12640384c5b86ce0cfa62cc3a50f65315e405886e98ab1e14443898112a5314e3778c5187061e3a627c1bf04f53136423896f107d312e30987c0989312ec2cc4c478f6631164b08c4392ea25ca620c7eb0f1930fe6068886987b08f45ddcbbb12fd30ee3e18747139530e63158592986f0de43c74c359712221a619c9290d4630c64038930985f185c3e24c2d86c20cfa615c6290b252ffe5ff886e985307ac3454c278e821ad2612c80d111d308e407897f0f8530861ed8070983f1f144eb4c1d92c225d4444831098370d8c1a04c198fce1e4260bc7e50f2123d64ba88f4982b0df43c94baf975e2232609c4970d2530463e18c0f92be30364c0897e98172f3c4af4c098efa301e4b18965129530162e487b2980712a43504c018cd21a125ffc94f12cd218e4ae886297fb1f9c5fdc36d0f1d2fe61c8889f901e227a5fbcbf306892fd64ca898f06da0d0c20e841b01312fce4ca898f084a108c04c4bf185ea2fbe016802b06212fb61b6879097d726bc5f4c4b70b292f9e251859497cb125c2744be38dce1e325f0c4b70d6d234e4ae88d297bf19c43c24bdd89461a825edc7e30c5219925dbcbb711112f661ec845a97af0d9c1a04bd5896e1bb435b4bd3909621e64a0887897a30bd41d5830c979f26044974bcd88fa1a125e5c0e306fe1ee418d4bc98fbe1e425e3c7330e6a017a5e2c3d500e12f062a38bc097871da42a3809897830b2404c4bbf8e862c5a5dec92f177726044344bb98a8e16425dbc97512c12ed644b8bb3929e24d25d8c0c906212eae40c8baa975f202c4964bad83fa0cb25d5c73100bd2ea62518590974f1fec0084ba58d221a2437a81ee974711dc2c44ba1819216225cfc827173b017c5cdc7fd10352e663a186a2972f1c6c58c4b958ff203345c9c7f700212e46008805f0fee25b440c4b8f92da1fda5c6c32d1717257c5c4c98111212e1e412896d11cd2e1620287c2970712dc2c84b8183fe08045bfc011010a1fec4b7882696fb209c0424b7b8e5a2c6a5bcc80912ed2dde1078099014a029c5bac36f02352dce07c859496e31b1c3c44b6f84261ada5b6c1c50d212dae248869096d31b4c3c44b6781ba16225b2c4970d212d8e24b8ae296c3077418e4b5f892e1a225aec0e30b112d6e54586c7151d2d661ab8a9896af2a645aac35b14bd2d4e57c86c715f92d465a78a9906ae29ea5a7c34d06a229fa5a6cb4d16522ccc35f8b40969b2d3459186c7164d2d3636086d31661) (q (ReplayFast.packedGroup 6 0x202c1a983591346267c616841d083633ac04c480b90d20ca44cd80e917d216544e184b312522fac4d1899f06ca202a437c027131e2654194886f009e26bc4cd800106b603a42cf85a1136626ec2ca85930a8a2fac4cf80e30b0e194c08a486f800221bc4cf832913360d6c074859509662faa405c32913360004367880a90df2ddc000832913360d6c07488691136202e194899b000203a4016802912521e244d1896710160d0443781f304792dde000836513460ca44cd835b01d221a444d892980020ca44cd802d005207f411e886f1016259c3c44869865231da267c0e3022d0ca600080e9132a263c4348929133e2f9c1948357069a26ac4d185950b2615143158c8901310ca60008329135e167c4d98929133e2f9c5bb89ab099e2224403896101d221a40d2811700020ca44d780d90b2a331c3c44b7797ce0004494899f10d20ca44d780e916ee268c2ca859319c215144e18bf30d9a223e4478cd70f112f9e494899f10d20d1c1c0836f1356268c5bbc02d00560bcc1888887101e25fc0748c2b0b26275c3098bf492530ca44d780011252167c4d9492986f621a407480e3022e161c329859290d30ca44d78be70001133e074802d00560c445f888688653013400080e9099e046c19489b3125226ac0d28b7692532654074804d099e046c08c8155125216542c9817d096e270c000899f086a0d5c0d3862913ae31ec64883ef07fa0cfc4d1432981d201342678119023624a44cf8001132a263c0138be90b2a03644e184a3096612bc2c9802502fa02641048cd313560b9c12d84d50682268c1a6832899a703a408d859302fa00045f489c30b2a128c08c8155132a10d41ab81a70cae0ca2267c0011252267c016802b068e0e041b789ab13460bcc18888871112203c403897f12c2133c4d9859d13761e240748cd30b2e184c3148bf513ad334e00084b7138631ee36389ca899f0d1c0168929133e0004015836f13460bcc1888889100e25840748be90b2a270c2578789009a00044c780270d7a1b0463d89bf099e162406c80251837077c345492986f6013400080e90232038c4d9892916ef16744dd4929800203a4026837b0232035c08d819b034a26ac67486bd0dee1bc44df89c3180224a4403896116ee334c3c44b7781d2263c60d8b7719d712cc2ca4ce999d2139c32b859699d326544c78027096612bc04c802503ba339e104825899cb06f418c4ce384160d02670c2130681236e4a788da99a70d444d14cc7931e009c35e86d90d9a26fc4e1868b0976077c0124cc38c4e32b6259859699370d1c00080e9023604640d280e313560d5c4cf4c8988362ddc1a14bf381d22fca194c00101d200b40158c7b0f12257c4b0880f100e24bc44483110f020bcc1944c7b8d7a1b042748497137d307e00080e9005a00ac014878912be25844b3880f100e202c4bf888910de0c445f8823d05e6269c0f989a3068a0fbc2138c1e98ef266c00086e113952fde4bf86df101e257c3c44beb800203a4016802b00522fac3c4896112ce201c405888910de0c445f8823d05e6269c0f98bf7134531be0f986ba98cb12443444c3b83ca1a2a619c4970b192f2e5e5811a97cf16844dd492d87fa1f0a46bc1f30d69226e5f489c290130dfc3c8405786fe1e3a000c9cf00ae000421bc3470f210ca64d186a503e60d02000c057139e00041a380e9005e00b40158029064a1af419489ab0fd61f9c3f089bb13a6275c4e58437134632c44d382f507560c4c444888d100e202c46b892d10da26bc2aa8be7099910de1a58c3313350ca635e835513361bd437786f9137e270c4d789cb180224a440389490e5a274c3ec87e513ae26ec3a385550efa10dc6704325868e1e4a076cc0d12e100064e78057068e267c3c98001131a0ca44d5832501da0d7441e896d11350c964e587e113ae1fac4dd834701d226544c78027064a30cc40489af009e04640718c3a90131bb44368c8913850d7e3a38c228653273c02b8347133e1e4c35e80e9132a263c0168029004e00044c684350652268c0768c5b17ae20f40f987f911360d7c11289cb05b608ec4358807125221b44d7804f023620244dd8bcb8cb2164a404c809179630ea436c6bd0de61bb466f48098c7a03a463d87f2865310d41a380e9132a0d3c4cd8c75135e272c6198c6480af273c19480571012267a434c2f3134e32c44d148098f2200b40158373070a0e1c4d189ab13360bcc1888889100e21ac637878c8b470bcc4d14329939e331c02b899f01d21e4c19485a3135e166c4dd87eb0fca26ac4e983b51986173c66945a390da07cc63b834113450ca64e78cc70f2600044c683291376168c5e487eb11f2275c4d587f910d220f4076432981d2273c2c98613198e015c4cf87930d7a00b4015802919360bcc40483111356221c44487e1101e201c4eb89cb186625fc435899b0f8a0ca411e4c9b81d2164c2ca854509461af40178029000226344d180ed107a1fe447c85a517e6222440388d7193613325f9cbf1134e2fcc19f4809805a00ac1798311110e222c407880912fe25dc6564cc3805a00ac6614cc780ae267c074802d00560dcc1c28387134626ac4cd82f30622221c444888b101e201c404897f117225dc66389bb0fca1f7c4e989cb13ae0ed416d83fd0871331e2c98cad8c262fd44eb87d90c66274c4db83b51809) (ReplayFast.packedGroup 6 0x28aa6c1c7bd0fde0ddc05380a51a9d225605580a70cca1fac2c98a2f149e22546bf8a2a9b03293c6bfc71d1a9525fe37386b4912b03a41fb8c5912ee25c44b28981112a25fc3e187410e8e291c37386b50f2607cc1a383390666289a6bcc6bd0dbe2f62684c7b51a1135de60787889a6302ac05286bd0d8e34c42734d3789761642688c0c50b2534266848a531476201c05580a700c201943328a3f0c12293c6888b8f1a6d344635e8d11148e1ba451980ab014e199468cc5a1147d344605580a70cca28fc3cc8a5b0e8e02ac05286170f8226144b289330b4228cc24b84e109461a843388d189a1328ec40380ab014e293c3cd8a4b1aee1af437986e70dea28cc5238a1f0ce21d0c6bc8a3f0aaa35fc3c88799149e1bcc51985550dea287c3738a470d7a296c30b87c1130a261c4b2894f12662534688877d144e0b6c6844d7f8fb21f9c52d8a2f0c2e1f0416d8d7d930e1df46bdc94f129935e63f286649aef1ed43c64d118d7a1bd468886a29aeb1ba45af4d7383d61bac3474d7187ee1f0a6b7c781065920a641480849adb34a419749179232245a6b5c78916e21b7c5238b831465359e4b08b709aaf167451b4d5181d20cba6a2c0a7014a0dfc6a74d398dce1a2a5f2c3ab0f652f665198b8f815602945f2480f80222e3c42648079aae3544403879114a5201e4038a271a72351452b8a5b17b2184c6a9880e9aa3355c4038a271a72351452b8a5b17b2184c2e183471ace294c407ca4f0e5a290c6b5880f12fe1f142028d509ad702ac052895f0f121af452786df17ca28ca6b4c7c11a4a1a9a677c66919dd359e5138385101228bc5118bf5076a35326b2c72d149d358e3c086a29ac31ecc0e88d5f92fa30941864d579a72022c0438d569abb25fc6adc981128d354e05380a5068e0d345118d4f81c604726a6c0ed0f65201e5278d391a8a295c6a98a5314b6184c2e18d4f0ca2356c1a38d5d145e0d841b48a23143e1b843c4895f12c2203c403897f12e61ecc6a683ab145535766ae880f12fe1f146a683f7145535761a3895f12e21e2464d86e114460d8c50f4d5b8152029c6ad897f101e25c43d9839d0e3a116c5258a2f0f520e945154d5b8152029c3e28d4d07de28ac22c83f7145d356636f87889a9f34e404580871a9d354e69c808b010e354c3c88d578ca2353a6aac71d1495354e69c8a5b1a8a295c30985c306da0d9c5178a23076a1ecc4b8880f12fe1f141fb8d51945635345274d4f8b7a18ea6a6cd051a971ea45254915988624526a4c0a7014a351e07c8373023535165ec808b010e17d42fd863a9a871d0c6a0c6710d4134fe179830c974703245d14d3d81d2165269dc0a7014a0d1c1a88d15144d34e603080650c5218cc3cc860c9a6f16845194d3588ee13825ecc06500c22f6431486330c1134ce0e8868497b301940308bd90b7a1822698c4b7148d34be2ce8a529a4312dc37684e69a2707f43514bd994b6344c51b86130ca2189451d856917b2294c3c8878d1a42291c4048a231a5e34c41c38a1e9a63293c5238a430cd21af43a38373144e0bcc618c1fd0f0a1a8c61889549a5f1bd450f8d2f06e6289a697c34705e607f46968385145d34b61fe8bf51a570cb4694c9851a4f259444a4d25930a348e4b289329a431e343738d1f949e290c38d8d198f36292a5ecca5b0c4a28ec51b85690c26170c5ec8a231a3228bc68f8a2705e634844af880f11fe254c4bf85b30f0a348c52587110f81348e3cd8d129a4328dc52d8bd9144634645178d1f144e0d342cf8a331a421e22493c78512a6203c4438927062215fc3424d218156029435e84e7096e163c523886f0d9e287a68fc0a7014a347607c836b0235346e05380a5068e345268cc625147628dc2b48d130c26170c1ab8d19101e25fc3e28d1787ee1e7c5154bd98c4a28ec51b86511a26170c52d85691a2e289c5ec86130152029c68c880f12fe2fd43e28a2f07de0f6422b4bd98152029c1a3835117b228ba68cc95f11e602ac05380a50f121af42cf8a3309ce13a42c78477022a03242c04d17814e02941b28d1581f2046a689c06500c21844312860e9a2307f450f4d0f83a20c52686c1fd1a170b6c11f4d0986da28ba683cc35065d34163a287c09a070dc41a04d0186fa1e3a67fc2190d7533f610c86b691830fdc617480d901a230267dc7510d4133e617d832e99ef0d9c18c4cf58ea21a8a679c32d044e10e2678c3f1065d33be0fe86a4974f0e7418c47fb92de1fea3fec7fd08f62e9a5cfcb9f010933b6179832e89eb1c5c28484f499d71d444964ce983220fec21f4cd7873e10ea669c35705ea0e7c18648199032017a663c71b149d2e4e17c87f98ff22e4a64dc3b50f652376042875f105a243c4a1426384c6099c2da85b3024e04ac27984ef17211f1e1fb87c687cf25b446e43e587ce01ac1f24c918f6625c4407897f170932261888313068e0e7422d4c7b8426096a610c3dd184131de28b8688983f0da419e4bf3896e2bb25f5c1a30c0219825f3c6e30d962bb425b8b3296ef146c24d498f8a361282494c7990f3a2d2444dc617161d21be1c081a5023521a61ec831a901712d435945a38b460c42194c86f13560ca44cd800101d226544c78027101626bc02786e50b3e16844d989bb034a326c2c9811b0c260ddc60f899e901721bc4d58329133600040748995131e))) (q (q (ReplayFast.packedGroup 6 0xfbc5808de30f8626144b289630e5a2bdc3758e051bfe2a0c3c482f30dbe356c25a8ade9c4f06943334de3889e2c046fe89fb146e105420b80991c6e378a712ce2515f92f7e6ae87c292ab25d44aa8bde9bfb2be457e8e2915fe37f4227841916061d1c2098a9d07de1f0c4c2896512c62dc43968dff15ed378e25e8de29ab71adc0f98973865a34a43e148898dde1e4a227c97315be113c4448e26991f356c57e4973991e25cc3d2844f0d7a1ea47234e4f8c26197a725c6d315f9391e723876f096a15242c84e47858e2f8271dc04d0239389e7138afe9c5b0e042294def870637ba715c95f181a3412647c44f11122bfc6478adf1c4f1b7c57e4dff868e0d347164de9861a222e4b2888a991f25cc22786bd19552f1e0f4868a92e7222457f8b53089d24e64ba8938929b1af43c94827829a115240dce450eae0214413896f10361cac394805e9113113c35e8c8e889f0e0457e8e2b15fe39246f48a9d089e2b7c51a89b313f237fc541834d0f1225844b3896312ea253c4b28973111225344c28e4b1c4e0b343be854f1bfa0d3417987c308161034042882712de206c71d8bc69c4f391c57a8e271c9b069422c4e4b9c921d147184dff9c0a37fa412c825010939263d28b029c8f38ac7238afe9c4f389c57e4e47889e168456f4e458bbe390e1de87b29c830ad4159832c9c7f103471ec61d0f8938ee1de87b31c7305241874e318f522bea713ce2b15fe113c56f8e2716021fa4718482180be243c4104e378dd6377a71ac15d0cbd38ce56f8e318b422bd2717c5c915e538b67028a829bbb377457b4e2b95fa38a61c18e259c4a37cc6ff4e2587061f9c57e8e251601389e3d48d5a9c4b1cb457b8e238dea1e4a625cc4b0b21113e1c0844e9c4319a457b4e1f95f6387638e8b008ff71fec0084e1b8d4e386607484a30b2d2e6e16e805f173621fa465c95d1195385e6558af89c2b0a9c152832c8d2707143494e1181920c3a464c96f11913806061814f01cd37e6026811a91231ea413d444f9bd22a742278af9096e1bc47008e050f261adc5418aff03e60bcc1a6878912be26044488d3d0661378e3a086b2889f37a454e8a37136a378c70086f71c0a1e4c5418aff05e60d3422787a516061e244b0896712ea253c444894d1c22114c22a82cd05d22bf43a3877d0a9637e2709c1ff0cea1a8a6fcc6f7009a067c6fc84e89c2328dc4da839d078e0f141868071038a383e24a86928d1b077c346444f8dee38145418de9153a0bcc3c98aff069a1e244b089751112113a706c5610cbd22c63a4874b010a22c4208444f809a046408d80c9089e0c440e2825c9c17185c704c7510f812e1e2ac8b870109378e6f48a9d13f628dc4da80e91c021bdc7028a8305e61e4c57f834d0f12257c4c08891066207cc37b80f7009a03cc12d825905ce077c04c80250966378a703c48b0d1138160f5882e9c07184c2c84e0195fa37fe57b872d1bfb1e7c5804dfb895e16426f8cdf115f937e624a80709bef01344374df58e362bea6f9c6f50f1d37c63968b009ab71c7457d492f9ab624ba6f7c6f90f2937b637c87929bd72bf46ef8b009bd30da46f3c0f91961379631385909bc7122c2724de1892a1a22467c96d119d377e3968af69bbb1cb457e4ddb84260cf2499c96512661a8a6ecc79b15f5375e17d8405072537565c287c31ba70fdc54c4dd184320d12217c1850312164a216c42f012610b26e7c6a71b9b24cc4b289850f85372e5358b1b16422ae416d83f7087137262128bc09b8f2edc1864dc58c0a180c0384dc38bfe1804038444b8896111419e4dc186e603e46e0811b09b216526e0c155034e05f42c94dbf831210c26dec6c10f12302c3524dbb883a03d419f4db98f461eac5634db7962636d63d28ab69b672afc1d28ad49b630d3c6d7c2fb1b5b0fc41964dab92aa1e12653c045194d36a601980370b11369e17a82f3152d369650a80989b4719a43358b2e904b25b4412450188e214026d0c033006e162a6cfc2f50619366e5da832c9b2307cc35248f792ca23da6c5c72d14ad24ae4b2892a80cb01943ce889480cb366c5138a57112a170c0328d8b144536363f087909b171e9c3d58a4b145636441d58c910e8a293a032c0651b1635145294065900e362c52988951b36289c52b80ab014e018403285c30c2219943ef87eb149e296c51783fd1b1a1f0c4c1897512e61c7462c8d089b3b1ea45154d8d949e1d146c64d9585e6326c1a48d949a6719a43628d3291b3259446c4d9b900e366607c85929b17362c5274d978ce21d446894d9592ee364e693832e9133230c44c4d8f83d61a426c5cd8b14ae363c44a4d918f46296a6c7c71d1b1b1e9c5254d8b912a17bc2fa8d57147d36260e883109b0f303c3e04d519aee1f1249ac967129e24d45d486a09a9735442c94d1f9af622f244acd4b112a347a663c79b198e292a6c2c0e90b25360e35f8cb91a4a1f126bccd250f81359610686b49a9722545218d3b9aca295a684cd4b1455225640380ab014e018403285c31a12295c306860f0cca225452d87df0fc61e945298a4f145e28ac6bc8d3b1b03316468dcc450f112256684806100ca18343078a57100e170c44a85c3100e346a6b5c49716b9346e52980ab014e199452b8d1b1b06288a68dcd8112ee25944b18d1b1ad6293a68dcd531a36289a6c0cbe51b02) (ReplayFast.packedGroup 6 0x37041cf89851316222c693880d19e6367a76cc21d037a1a2a76bc80d13153b5650c840506963b4e0fe8eca9da3349c7324ecf9b3e3b360e2868a9d9734a47324ec9880a2eb2763c6f30f193b1616d835508713b0e37386f315cd3b061c287969d7f0c3c1c9843b027202c40b18ebd825e034c75dc83710913ae6202832e9d6f19c43a889011d6b260c3e04eb399de0db456b4eb1892e1bcc3444eaf8f362ba2756cea90e8e3aae3cd8b389d531e6c5974ea78dce1aca752c49715e13a8e37486889d43124423a4e9f9d2e34145a04e9d85a21df274dc79b164a34145934e998812101c5cf4e978f362cea400c0d3100220e274acbed15993a4e1ce87ba9d230dcc3c84e8f82562e42746c83710393a2e3cd8b3e9d1310143cd8aa69d0f1bb43c64e859476007400c801b11693a0e1cf8e8185b6257273fc2f5120139f61c287909cf71c6c5a14e79908220a273bca191ceb24044c14e73832a200c4284e71909e0652736c66d1cd931a61fb8c6912dd39be4238b7c9cdb19bc5bf4e6b91be13da734ce6906b60d5c52e4e6994c60d6453f4e679cce0d4c1ac8a7a9ccf29741a68a5e92df0e7c4b7492992522c72732c2fb0659398e2c4846f0b29398658e85c9161d397e31b86390039397629d854509cd396e1f883a5087139662a98551173d395e07283d70635395653585a114c9394e54d8a191565394659085c91625391e59686db14f10b0e16182c7038538de10b86ba9c532aac5618a19169138962a2854108e901a603480670c1a3682702c0470086165267ac67119e9374e58c85c916152efe6d58bbe9b830fdc2028a989b571f1450c8dd299df28645548d05154d32e659f872316592efe5588bf5152d27de4fb8b390e462c9a50cc4050f89285655e8aa505f610141c84a11965a29e459b8cef155d1dc62a4863b0126061c3b886ab0b29283601a80330639281e5df8b1894071b5c3708b2893ff029402749fb8b12161c28d860d02b2047426e804e93ef1c743968b2493e71cb459449ef93c61cb458a85c9160d27ae2c4815d0b09279e07f833e93c72f943968a8893bf011c02286ba92cb06fc4b249b98dc21e224d8c37314f526760e88bd093330dcc5514981863a0c6c14e81f092eb1bb43c9496f85ea0d540e8830c89a71e4c07c8dc10b2a0464269858892db0fc41a7843892cb0a540f7495d85f60fc41a781fd065a256e641843892b31afc65c4025939a00924abc9b512b1254e4d68956929f26944a9494193aa253a492c9bd1281248e4e8892492432724491491f9362248248ec9a1123d246e4e0891c9233267448d490f9352246245ac9b9121d02664cc88b4808300c4020404f8062013a025c09d0072012a00ec01d0131006e00d80988033006404c4025942200924acc9fb0049255e4f9802492a727ac012494f943200924a0ca030049249650a802492472834012492193ee009248fc9e70049247650380249237278c012491993de0092487c9ff004922d64ef8024811f023c012408d811a0092023c04700490116022802480830104012409181220092021c0430049017e45a805e802322d40084867916a219a042c90f010923f648788fc90a7243c4294817921e205a41dc90f107521564a08854903f250440f48039282200a400c9411001220e4a0888290632574418482392ba208a3ffc95d0ffd216e4ae885a90832574420483792ba20da40ac95d102919ee4b7867a91bf25bc46f487592de21d242cc96f10b120d64b7883491cb25b4472482b92da20aa439c96d10e5217e4b6885e907b25b441e48f192ca23c2236c96508d924064ba8daa91ff25d448048a192ea2282477c98111dd230e4c088fe914f230c4534535923214d205fc919017d241648c89048377253c0dd478592b61e12478c9570f0923be4a9878491db25643c2467b923a19ea472c91b0cf52316492867a90ab248433d4831923e19ea416c9230cf515ce4788572905723b42b9482391de15ca29ac8e50a6911b6462846c837721540dd40bf906202fa042c82d0109207e415808480bf208c02f481d903a017a401c81f00bd004640180109003200400847ff8ffe0042458c74711612e0601e8b809bc700b46f14dbd8cd236f2354c6710d5137260238dc898a31bd46284dbb86d636ea5f3c6e117cd2fae3f48bea9787011c5e140eb807603aa170c0a105c10b7e05082de85c702841714195813e06520cbc09f032d034e01580d285bb028416e41d9805a07620eac02d03a9075e01681d6840b00f41024203807a080a103c03d040d12ae01f84aa895b00fc2564483805e120a240c02f0901121601784848aaf028c2ab404b8052012a2acc0a30ab1034601580d09c031bcc3c94dff86f220ba6fec3751c0933460238cd096ef00dc5bb498f806e263a25fc047097d127e01b849e809f010402745678156159a2b2c0ab0ac9158e055856281cf00cc07342eb81520baa177c0a905dd0bc605482f09783011c5e04221808a088210ec0450439126e01b849a85db02a417641a7814e069a111c0450445087e022821e894300dc250449d806e12720f8c03503e107be01a81ee9b7300cc70045018a2614026dbcdb91b6d378e33486730cea1fde00881d70fee25b442b444f87022bf4712879f089d258e25e86ba889f2bfc6fe844f08262a7420c8b0313f628dc20a84170132)) (q (ReplayFast.packedGroup 6 0x2c32231c46308f21af43c68a03168111e623184790e3620ac4c18c690e0a3a5274dca4514122e7a74aca191d2a3acc3c8482b88c611e4634882b068e0d2c3c88e9595b22aac07c8d990b2a15146dd863a9057074433582f50d251c9674a8a9e88f32ca474d878d0f22261c6bd872515ca1bb423c8b228e4b2c9c2aa87450efa0b6c73e8ad088f33b544cc446385ea15d41ac84790c2e2c1c4db8a390cd6074436d878912c2325c64e89010d0a0c3418880b50e4a1c9c23183a91056206223cc4791e4e1af436d86cf1dfe2c8a793c35905ea1e244b0895f181a3414593866b1e4b0744349447988f21b6c383c6e515c911e61ac82f50aea1e244b0895f192e327460687c50f82102420387570e0e2c1c4fe8a3915c219ac0e8881f11de1a1418880b508f215ca383c3590f12258464e88ff0e0e3c8e2d08ae48e0f0d6417a81d1061a1c1c1ce838b0f76170c2db4f1d8c2a3c72790c3f117453c7e3c4869312c13c765a58f1b965a3a2e5e78e8a9e3325b41b98aae979f1c6c5a24ba39cfa2b72349cc97193a1a145d183108c2b2f3c34986130c2a2c845008b1f137628f45358b05163a2a1c3cd83590c3e188458c8f1b17063c6458b4f1b963a0d6457186e50f12257c6068b1b0e8a2e1449acd99154118563498613179e185430b8a69150a2c4458783590f362c2c30c8b8316121b3c3a88671126a1e2230cc5a115c118563498613179e2d244eb8a1b14b229e45a58b13152a1e6c1ac86150c322cfc7158b83166e3c66367878912c206ec4b34f178cee3c4e2b7890083772ecc17a8671120215c42b78f0d0d461d5441487ff04ce071c0dd4f0d83f607dc5bf4693979e1a4c5a48b21152a3c345a48a7906b22cdc367878912c2327417a8f131e2b125c2c480c916da0c42789ce2b16913c365908f0d1dfe3c3a788c6e50f113c3e7158b209e1b1ba4715c5a115e11a4e5e78693163e29ac58e8a870f360d647158b189e0f361c3c44e2b9c563c1c4c28c810f123c2e3728b5f15c53c1e6828b1a9c571af43c48e2b16351a4e5e78693152629dc5a383591e0e2cd436787891e13257c60687c10e8e2d0a783cf071e12261464087890dc22d0a784c7c10e8232ac7564f078dd23ab62d08aee8d271a4c52e8a910f362a347568a8b0d9e1d4433887c1130a348c64086a10f12128c5b98e669d5b3ab42d08a811e03125c5f484b70b1204142724ead8dd22f762d08a808d271a4c5ee8ead130a348c6408f0114ea3b545558e970ea219c45af8aed0da23c12780cb5f1caa1b3c7804bdd8d263ab44c28c811a461af45ee8a751daa3a5c55587510ce23c163508ecf89462dca5eec6bd0f12399c1ac8a730f3603e43a38a710b2a19c45ee4ead8d2a3ab25d8c79b15a91a4e5d8869307ee0e7c3e289851316222c640880d1d9e0d5c669878908720714119868f092e3952767c39f14ea0d547674eaf99a608cc21c469397621a4c75789851312320448b8eff1b5227fc7828a5315da2b645a085550d121a2c248849918421eec2e18dc50b0619340f1818d124603cc08a4f058b42395478086e115d53abe3e08e9f0e8216846558eaf1a0a2baa349c2f5166629bc75685a106b22614573888b092e1624064869306213bfe5c18be9195615240c3863a97631af45d883f7073e1f144c2898b1902203477f86e91e023c0e53a8ec516813bf616d843897632ec475486e91d5e168474b4bb18d7a0bd477e8985130e26244458d27190235ec48b8eff0dd227fc7808a7515da2b645a085550e8a1df45d8834706962aac07c85930b2a046c2a2817d0c752ec61668a531b523b842e186030c9a30840c6845b08ae0dac1f78aab065e0cb4074822717620452780c78906b2395277fcb3314de0d643c44efd9d3e34142d08ead0dd22baa77dc5850f7612646104ef986d63bde07c833e9de70e9c0e6830c9ddb090411f81ab040d2f3e3c687910dce2f3c5888b1f152629dc5a58b350c2e3b54761c37315592f3e3c686f30dce1af43c88ec30c2616442518eed164229e45a28b3715e21e6c2aa8b3f0ce21d0c3508bcf128e1df41c282db15b93bb6776861716362c5c3cd8747163219c43508bb3130e1f0c5c283f715420db45674eed961a2c243a3879b161619c43508bb3130e1f0c5c283f7153e0db45664ec38f1a1bcc37386bd0f223b0c54a8a5d150e2a3c5458a811d5a1d1c2aa8985130e348c6bd877d05b629fc3cd836d151a365c53d4ec38f1a1b9c3c88ec316423bb476b8eac9d871e3437387911d8629e4777cb45166e0dcc1c28aaf1d062b72761c2f50f220d1c3c686e70d7a3ab44c28983130e262c4458d23114235ec4068bef0f363b0c77787511d6e19c467a86a1007a128c2c88595030e18ec28f8ef307ee0e7c1878d9f07220e4c21c81ab054610ec05080b508d2058c5bf4ef58ae215bc0948b7e9de71e447788ed51d220e1454c4ef19cfa298a777ca711daa0dcc5534ec38dce1af45988a6f1d862cbc3a2877d070a0b6c5694eed868e0e245358b171daa2a841b68eeb959e3ba61cf8dca9dcf2b241b68a9a9dcb2ce42aa8ae89dc723c42d985b51d6e19cc2838521024e13dc1f388189d871b9c761855516613b862c380c91dbf3a4c1874ead8f823ab4682875116613b763e28a1907ee2ab45fd8ada9db72bec6828afc99e70d1c17a838906e60e1454f8acd177e) (ReplayFast.packedGroup 6 0xdb456d4e898f223de474482f507ee25bc4438b89065e3b0a7b3c2f5130a3afc6938adb06da3ae45564edd94ee3d9c5958f7b1db93de61a58f789dbb1f0476e86e716861d1c59a4f7b930e35ec7bd4ebf931620344c188a1130a222c17a83f7073e3afa7bdc78d0f221af437986e716862bbc59a85551daa1d1c556877d06da0b6c56d4f799d222ab27b3cf6714ed3dc602f890b0bcd3d9e6348e889dd70abc6384edf861e0e4c21c843b016204e416780d3106e20a230acf670725118e2318615152a2a0c52e8a871dbe16745484edf950e2a1430b8a83086e166c3c68791150226c4376838505f62a2c53f81fd1a5918562318615163e29ac7758b1d06b23b7c612896b1edb3dd43c44edf95ea29ac5828f6d162a0d642b48a3d1376280459082f51dbe3dc430f86211ef20c440e2879b1632167c5718f750f1225844b388f50376160458b84770dd21a3a7bccb0515ea29ac1ac8569147a26ec50082f5019a3de44c28f750f1225844808f431edf188430f8f171edd3dd67ba8a6a9ef329ac6408f778f123dd63708b1a9edf19e43fd8f6f16f93dc657a8edf16423dc47b9c7c514320fbc1fb8aa11df22b3a7b8caf5160a15a417a8985130623c447f85b30e163d0a76fca6b05ea3b7a7b7c4070eb21f0a76fc5c306b215f476f4f6d86b215a451e89bb14020bd40e886db0f12258464e89011eaa0c44336866f019e03343fc88190e5e2c6a775c61514d63bac741ce8316293dae37386889ed31d145c24e838f1a1e44373838506e62c5c58d8acf1d062a827b3c8a713153bae535843707123d9c64e88b90f220e147754f6792de3d9673e8ace9ec71b9c4cccb170e8e2c6a30ac4630c2a2c0c4cc8f618b3a2d225b6c47716d9266653c89991eb73b6c5964eef859a1df276dc78d0f221b9c77749998f220d1c1b98385155e2b741f8896f073e327445c843905b62d1230ac4630c2a266476d86170bb7167457945d78bb6175c5ce4f5586b23bce17a8ef29db7167476d4f47862215ee3bf857b0d093b6e30a835916023cb44af8c0d0f363b6a796c7890dc22bf24ccc99916022c445a386171e8e1f1450c83f71e593d1e30b85c50ad2274c50b82f5130a260c4c4898b11e223fc48b880d0b6616d4093812b02523d1c3c88f53068e0fdc1cf843905b62d0a4ccc9991eaa185c5878f5b1eba2c1a7afc7471709119623284829ebb1e343c886e706e60e145848b0d0e8e37527adc6170c260bd43c88593068e0dcc1c280e9153e2b346e0832f186b30d44b74f558f8a0fdc1f783891eaa38a47accef915b13d561c487911d220e145df4999930623fc4c282f513322bfc58785690b8a185c4788f4b8b661c2c74b4f4788d631a4335866f0ff6004442788e3032a1934283852109ed266617a89990c2e187430d8af31e8e2c1c3c68f2b147227f44db89851a46260c35e86e70de62c24570867119f633d448084a70ada3c327a3c985111625bc7a3499993322bcc7a58f55160d3d5e2b5856d0ff13d563c686f30b362b827a5cc691e8f39f456649999e8e26647a58f538f1a1e4474883851ea33d3c76a8a989e97262c406898311fe22844c2888b05ea0fdc1cf83550726367c187843b072210e45f781270256071c0e6809f059e09a443d88771076208406985c70ad216cc478846b0ffe1e6c505499993323d2a407c80f03293d2e17a878d0f223d2c2b48eb7070a3d3e56886e715a53d2e57b8acb0dce0db457c8ed5153926664c5880d130a348c693888b05ea0fdc1cf83550872367c11982db044e33d4196878d0f2226647a4c6e716613d1e6348f4705ea3d243c88f4b070a19a45698e871e9b166c5644f4b870a2b2a7a4c983120215a46ec4f4793060bd433589010ad23d1638d8afc8c2b299c30a8ef18b3a29d23b8c0f9022d18565348a670b8a15a4778861713c2266c17a83f7073e1f144c289831a4e23c445088ff07260e442d9812b025206e423587fb107e1e44075834706e60cbc52f44638c2a118c58f8a6b162a2a1c0e882f50ee22c741ac86db0f1225843cd8b190cd61a4a3b8c7910f1a1dc47a1c79b16311dc635e834705ea29ac0e88b210cd61a4c44988b913061dc4567836d154228642028ee9865e36163098d848ee30e2477444638c2a118c5448a930ee23cfe3cd8a8c9e7b0dac19e4f379e2e2404798c5710ffd3ca61fb835b1aa13c7673e8a7e8ee31c6c54744639e3a18542318f290ee23cdc79881d106b20bd436d878912c23274186895f181a1f141c58f3d1e7e2c427a0c52d173d3cfe64e8311019223fc2c386930b861dfc2da4f3d83a20d6436d8c9d0622032447f85870d26170c3bf85b51e553cee0e886690d253ce639e805f127d1dc63b88f3796563cd63cd8b249e67089c73247719e621dc435e86d70f1a2d02798c6171e5f2c44795c79b16151dc66348f2b0ee22d1c744ce7d15b51dc674b8ea903a20bd43c68e870f221dc44c187c51d223a223b8c347193a0c4406485870b12180c24e802308de398c2c881870ee218ec35d809706720872795cc691daa3cac5a38f2d95b62fb45564f2b9d2e19a463481d105ea1e441a3869313061f14744836d17613ca62318a771e4f1e6c53844638c2a118c536871b14e53ace4158e551d2b03e45f4482b9cce297c3c48c0f1431118e78e861508c639ec595446388c6185c58384798e36)))) (q (q (q (ReplayFast.packedGroup 6 0x25dc4458d9f038e0bd41878ef317de25ec48b8971181a227c2038409095a177431f8fdb173a20643e0839716fa21cc3ab8268895b0fdc2038409095a2e744278b7d032a186c650864c895b0fdc203840905ea0eac25687c11fc215343ab864d1f0639c27f0c81f16fa20e47c180d3016a02c44788713072d12b6203840905ea0eac30d84ad16f920b65be8b9d095b1ca47c141b7880e102417a83ab17ca39142e185dd118a06dc4458c8117de367c779830f133a071c5ce88211006032446888390c7e192429a80d3001a02d44788005095a2df229ac58715fd12b63c485a10d9e12b4416881b0e161f0429a8988918b0eac5288a35111e29042d08a3110cf125c2c248179b3e3bcc2b9c1c7172106de1fb840507de15cc0db89f10cff3be44f4457393563be44d144cb892216120dbc98511462f942ee83ab1c8a101c20485a905ea15cc31f87c1103606dc1cb8289173a20845be887b127a1d34134873b037231544ce41b78f820fdc203840508120bd41d58fdb111a221c62b88ef0cfe073439c828d036e04bc005800d1fc2333c41688c5102e219c10384ca9fc30214414882d102a1a7426541b79092212c40a8863103e333c26581b7040d19fe5ce88211006218443f8b7d127a212c667874d025e0b8439d800b03a219fc10382389fb70bd4779830f100602c4425812e8ae726144518be50bba0eac722840708120bd431f87c110363f6c1cb82891042200c43d82690016003c2b94fdb880e101420480bd025e2124425881510c6208c40f8803001e333c0e68ef3051a081c4468c57099708e411b84cb009521e62318879164229e47adcf5b17470d641aa8ba316913d6e2ec8be512ee222c2ce899d1eb62d2243cc4631fb621e45358fed1fc23fdc17a83ab1ff21f144c289831116310c187857d17c93fe617a83ab02de0e4c4518e83911626747414fe19fda29ac2d48ff91fee28f44dd82f507563fec7f087c29ff71d3c58d4ff99fda29ac51e89bb140216a47f88ff786aa3d927fac2f512ee25c444588f1113e0e4c1c881b90e2609a402c81cd025e3fce06683129fe30bd41d58fef18e63f864c289831116310c4508f8d1de62f941c985e11fc2211440c4fef85ea0eac40f882510963fbc5f285e10bc620645fccef305122fe44434fef85ea25dc4b8888b113e3f841c94fed94d60bd41d58b1d06b23db44b0895f114230341c887c30e123fae3d38b189edb3db458e487985ea0eac2ec8be512e2227c606839307221f0c3e282af0c261874778859b10f229942c884b714de1d1c539487992ee16a41d5887906960d5473e8fe99b322a6243cc2af11160bd46cf8ef3061e3f840e38577109623c443c8fe78e2609a27f2c0cf06253bc630d861d0c263bc42ec8be512ee222c2d483ab0b3a284c5288b7d108e3f847f1c34b1f453f8617a8f8d061e03340974fdb88c63f747ed4fdf976623b27eece7d1d2237027edcfdb1de229aa7edc407080a10242d48e89140226ec51e8aa1163a0d647eb8fd98f12167c3678ae31d2a2c5a7ebc35905ea0eac4b0895f188632744508be51eaa367c7c6830f0a1e071c0668579103220743ff88ef108a21cc33b812f1fab09a41cb4fd3868e0d6477b8aaa9d130fdc20283ef0b3a3d64555446388c63a243ce8a929fa32a3c3a38a8a9f9f2a343a28a8e9f9b167454347fd9f9623bc34283010ff93f2e337866d0ff53a262318e890f3a2c7a7e4c7511631244640289110c453eee73c8173065d3de658d874516313a267448fbb1ef22d2a7e3c56b0ada1fea7e2c2cd08b13b2e3738b43166a1d1c0fe8ecb0f853efe0e082789ef329dc7df83591ef22d1a7dfca7705ea16745a38fbf15b60fdc1cf8fc312de2cac748878d155a1b9c5a18e8116693f0e4438c9d181a1f1430985931f7a3f0607c8aac9f7f167473e8b469f7b224c4c1832f1b0a1f127ddc79d08c53ee640a81f7009608f27dbc49b0d213ed656e83f1155d3ece7d882190b3218c47c34fb1843212f47c34faf807200f411e4fad813a02841204fab865e2aaa7d4c2a9056608e27d3c2af173d3e96323843a9cf30cbc7208e7901d53e8e6cc8aaa9f4311dc3484f9f9f2609a27cecd49144d3e6e3a38ad297a704bc5e982689f333d3c3a38ad69f2f2c9c3a28b249f2b2b543a28ad69f2715ac7c8c67711e1220e1fb88830f8939be1cf81910875220e4c2888b1f1a262c406898311420bd41fb839f1cde10e41c983911b3e0c3c04180b1035a04bc424884b10b6220c40181d70e5e0b7a7c6c2f507523dfe067830e9cdf262c40689831142261444582f507ee0e7c1c98391061e10e4058812f054639ba744c4631d121e747bf8b4a9f0f007400c80449eff3dfc5808a77168e184c1ac8f0112be2e2417a8f8d0f7e3e1a7c7c30f02760e4a7c3ca77168e0d646cc8f869f1b29dc5a38b0106b23c044af8c0d170a3e2e6cc8aac9f13142438b4f879a962ab27c2cb8316693dfe5a38b0114ee0d64780895f181a3dfa7c1c84710ea09a41cb80b1025d3e0643a8b7c9eff3df46828b429efb1e9c59e4f018f121af436d86cf0dca2cac59a8f0115dd3dee0ca864c9dbf0bd41fb839f1dbd223e0e886db111e367a7b3c88b1dbb0c3c761c0c90b0d3a2623185a90f3a29dc5a58f791dba184c3c685930f2203a47b38e8916561b9c5a18b350e8e1f0c5c283f7155a) (ReplayFast.packedGroup 6 0x25f45f285c90e4940fe28383f7207e185c4ce8f52a07f0fdc20287248a0f0fdc20283ef0a0e0bd41d587af071240cc2e4861717ca25dc4b8888b19023034187899d019240e481f8b28a083125c2c4503f95b22aac81ec36b0b0e162428d84970c1a27fc81dc159023940e63c485a10d9e394e81b8589092e394c77c8ac8a06f2a8c81acae51d2a2c8a819c3f7159a101454f903187de3be2817c6bd0d15141e17a83ab0a0e40b44db89fd14722bcc2ec8be512e2227c60683910f861f1463982af0c3a3fba816c5c90c2e2f9407687c4913717645f28971181a167444d87c48a0f10141fb88790a0e2bcc54e8acb0b92185c5f2897712e2222c606899d0f822bdc5fd86e71c2f2be43a38afc8a0f0fdc203840508120bd41d585d917ca25dc4b8897b1116230c606891717de367c7c68ef3061e26740e380cd1c2e185c2b487c10b6623c4296871108d6141c814c4f711c6017c4ed80108a0f0154283864d0b360654426882513d228144fa8f2186e6380270bc5d917ca25c444f83f713fa28e44168f5290f321e45798aff0b92185c5f2897712e2320460687890f82168435e86cf0e82385c56f4879880e102417a83ab0bb22f942ce897712e22c3c4e78a1314a2222c4618c0d0c2e15a46cf830f0f8216cc47881c7019a14b42358b7e906320c453c8ba310f220c453c8a5913ae2c842d482f508c60eac7908f8f16c62d248148887184a2e2444f897d07260e445f282890bba200c425902b065e3a44557502b82d602dc097502996062d8c5a48f8f05ea0eac187902712ee25c4693889f072602c40698e9110662abc422832f02d604ba813c3ab05ea0c3c064902597ca408e2e185869e4321e44188b211e42118a80fc331155d3c8653c8b631e422d227fdc1fd0d4d3c867488f21155d3d9633486c50d093a960b68fda96c72c0c17a83ab111e2cb45b1897711160c3c06485a11d4a16225b1c3ab111e2cb45818be50b8616844338af0816b02c405a839712020ab42a6483190f216a4231883114d62d8c638835906aa3d9458e4c71947a26ec50082f5075640744bb89711116227c606830f07261f0c3e28c73027602c47fd816f18e1407617a83ab17ca143c5fc890b027e05241c98f67861e222c4514b87827e0e4a5b1c3f7159e2d8c1ac8e7d16392d8e1fb8acf080a2a84204885517da2c72485c5e51006242242acaf505ea0eac4478b1510aa25dc4458c81061e1e2406486e516c6162242acaf50756223c58a8a3d13760bd45f285c31ece228c42a8149061e30944b587890dca219c57148558a1e0bd41d585e5120e242c484884500be3bcc144872b110e30941cb896b025e1e24005800d017a1b3c42a88ee906321e42d48463170e20c480e8347203e40861a38a1f1cd2399c6cc8ef70c6a18c420d801d0032006c48c501f8f2229d280ec99b143a0bd41d58f8f203a1f144c289831116310c4508d9f061e2f941c98391050a06b405885dd103a2084401885b10f6212c0eb812f0e4601fc134501d9f1e278450e82f50756187430d900d12ee25c4445889f181a0c3c1c983910f8602c47754fa785ea25844af8c9d114230346cf83910f860a3c7d3483190620d1c1a5835906aa1e446d2caab15b2294c6cc8ef70c6a18c420d8da4a037006c4914ebd9fba2aaa418c8310b520bd41d58f8f1d7a406617a83ab17ca170c80687c51ece2612683c00117de341c4d150178c3a0eac5fc8be50bba3e3c17a900f1006001401d89e910960cbc0978893202b22841c94f8f85ea0eac7c748c58b520bd41d588c51d7b25dc4b8888b113e303418783930f8a02c430e8ebc918b0bd41d58be50b8617745fc88c5201a1f144c28983111622845f7830f0726200c058883901a5403631f8be49063402c806834b1061403617a83ab201a2a748098f8f9c8a25dc4b8888b113e3e3a809ca35136616a417a83ab20261f144c289831116349c62188a1065e2f941c9816b0bba3f6a809c9f9146a26cc2d482f5201e40466218fbca01f186c30e82f507562f942ee8bf9173a20845be893d201e1f0c4c28983111622847ed8392a01f0bd41d58759055e1d3c1c8873b1146222c4ce4bf985ea2fe2746ce8d01a5403619185a91fee184c73e87c51d7e2b2a805ca35136616a457f83591e5a402617a83ab12c2257c6218c9d114230345f28e4507261f142ee861d1fb52e1e5c39007880a297c1fb83ef1fff3be45314b8790f2118c5c383470f223ffa802c0c906253ffe2318879170e0d641a38ffea0073b0c18950018ea22cca7ffc4051ffb2aac7fcc3ef1ded3f860e683129fbb184c6cc4b879fba06da418ce911539206e1d5888b1b3e071c4ce82f5061e3bcc5f7840708122f9472285dd1fb6200c40e8819107221cc41280d3001a02d4478854d072e229c4c587c1199e206c418482d880e102417a83ab0c3620b22a6c70d04d112b6064858713f106de20281b712ee32042568a51144a1e242d086cf14623a5452244ad87560bd40db897711160c3c0648d9f038a26744bd891712e2303464083f7080e101420485a91fc21e242d084ad0d9e1b8402d85df028215342d08ff90c9a32845c34ff999021e2435e86131b321a2c5514ff79b322a727f0caff15562b645948589092e27fc1b58e7181f20462256c977190210143c485a10d9e12b42a6c9e913ea3a5450444ad8756)) (q (ReplayFast.packedGroup 6 0xd741ac90710dc21d343a387f50f1225844b48c9d122e2fc47aa879d0cfe168472983a920ce3be4512506787ee101c20483ef209e207c42890671df22a7a729c3590f8a0fdc1f78a1905ea0e24447830f0192394a7bdce591ef541c676487c10f8a0fdc1f78a1915523bdc1b585a115d63a545698751176141be0ca906d903e2142835c21b0d7541a66cc8a24a0cf39645ce81950b8e1932832cd9913d1418e10a833c9d933b24830c929168d417e45088b8a0bb32747de505b83a22caa764c6130b423b2453b8aef06b236645c18aad166a101482cc6cf03fa1e245c58e649d93168430b8ec920af1e745344ec98c260d6476487890d9e1e745708b8316113b2630982f512be2e243ce8ae11b322e0c54f8ec9161141466cc8dc09eb30bd47ac4f739b322aa2231c463163a41447b950558dd232aa829c40512694146309905115e93bae17a830f07260e44066816f1dd541462cf8ae31b322a845c28b1b0e8e2e0c58b500f8c2e2bcc2ce8b0e9eb30ea471c4e298a1e2e725fdcb7d0cf721d413444638712118c33d8a191c522e8e2ce8a9c8cf719ec5d14bf384d20e6233dc61b0c3a0bd45f98a3513f22bfc54e8359080a2e14796896112be32745c48e79065e3994720800b001a02bc05c81fd16fa2bf418889010e8a074433d4bf38c2616745558b8516821d1c599859b17e616425d1ca75113b1674533450792ce2ecc35344639fba1f042318aff15fa16843a38adf1d2a2be2231c7c507ee0fbc2ce8f5886bb118c2838a9514ba2a1c44e8a850b920d745d189851306349c5fd4ba3950e2a1430b900e86bb2a1c54285c906ba2a0c52e8a91174626144c18c811886316453f8e6d1e3b1e241a38cd99cce3bdc6cc80f90b2a106c20e854520852e8e5438a850c2e3c7244ec50708c62a545438a5d0b522e8c44e89851306349c4508bfb1d2229ec17d840519b20eb61d682890721336620285df0bba28844cf8819108a1e4417d8347070a0cbc53f902b19b13a763a78e9ca09f10242038b7c97f7310c5fd4f0b86da29ea5fdcc5914fe1e343c8834706da29ec2028e6503fa2a2c3738f0a913b141c2318a9517462a1c44e863f14321f143e08a7b07ee29fc5fd904d9512411e3968a8ea01f28643e28a7b07ee2fb453f4fcd85f63ae244ece9114f6101450c8b850c2622746218437208d2e8e2838463152a0d745418ba3130a260c6408c43209e170c5488fcd14ba403c7948789209a29fa807c6db0dca403a827ca9114ba316453f8e6d0f1241361a38e671dee366420d841d0c62410a7e6ca5d0c2641343678fcca09b184c3c4904b9b32399a5d1c50708c62e8c54a4fcd95161b945c18a8097472a445d18c431f9a3c72807ca8910ce2a027e6c6131b3229ec73382fb1eb710147de4ba3950e2e8c31f8f1d94321f1453d83ef07ee3be453f4ba395222a1c62c8a7f17463b6e50c87c5206229ea736c6bd0db61b945448b5f15012e8e52e86131b3229ec73382fb080a16845408b8315162e3636781fd171a1e221c7c97712e2230c2da85b302560e3c2968e6d11e10d767e68a911eb62a1c52e835d14f60d3c78e489d8f660eb41d7900e86bb2a442ec8a21133e0c8c5d190491306310c3d98c59075a0ebc1ae8edb173a2272824cfdd0f893d6e7e68a9117463d6c4b88c43181a1f14309904697f72fec3738fd0a08f366453d904585f63ef27adca871f9a3d6c54850439446006400e801b1239403e543861b0c3a28844f2899f201e2df45ce87291ff9403e3ac8ffd8f4e2a327adc5d918b229fc1c2859b15023804785c9e3151d3b6e3998a8e97470fdc78e48319cca29ea283c4631062141c53c8ba314f20eac7288be51e162c0c4bb8c8111162c846cf899d038a2cb47ad8edb169113b627685b29eb71e242d086bd18262bc2785cf5b1641141e41884630a0e3c2c5358a69205a3f661f7840514be0d1c77b4f0b8a0e20c4231834b06b23c2c7ec8ffc9fff310c5f24fd9a05a3f645874ffd95423a4458e4f0b8a0e0d1c3c88f0a9fb33a4454f4f0b8a0e0d1c1a583591ff938be2ec8e2e8a0f20c4231850714d629a4803902c9d073ffc52f450790620bd423183ab0a0e2c147858e83110e309444f8c0d12fa0e4c3e285ab17c93a0e7858f5d1d062bd417a83ab061e26740648b15204a25c460687c31ec61e32741cb050b9e2f9474189769ebb2c1417a83ab163a3f647ae8be5204e221c44f900e9ebb25dc4b88c81181a1e243e186bd0d9e1b947ae503f92c2257c450900f981a0e4c2d587c49fb32c7457a85cf17ca25dc4b88c81181a1e243e1859f0d7a1b3c7aec74115c632ac58b4f0b880a0fdc5508acf17da33ce58283ab163a223c58a8cf31eba30944b587890d7a3c2a7aec3ab163a223c58a8b0519e6367c0e28f5d12ee32043c486bd0dca304c5714f5d8756367c0e381c505ea0c3c7798b1d111e2c545828407081228f44dd8a0117ca143c2ea8b9d10422df443d893d0c3e3d7405a88171e2e1cec370874d1e0d3d764b0902f0f1102d645080b499e72c742028aa115ea173c5f2897719023f62283c83108c6141c7c7902d136e27f451c90090e4a2c3c6798887184a30344be900f0f8933ce816899d160e40b46798971181a3d72679d02d147227f44db8f8f201e33cc3c847258f12168435e86cf15c23bfc5844507880a0fdc283903f184a) (ReplayFast.packedGroup 6 0x27fc577855520f61e4c556840506963b2c82d89d314aa0bd47798311170e03241978fc10231120644d89871af62614691892b130606dc392868316220e145a1861705ea203c4ba8b350d96380459581d10cd21d1c2408692913706dc392868316220e1430b8e528d0715d40db835d0fce1a0c4c289831316222c40688cf113636961fb8c45873e3b1244dc5750fce260c4c2888b131620344678989122e261c6bd8d2705ea2b344d58a2d0c2e226c6e08a9906960cbc1968ed51de603a40f98ad317d227fc56485550dc62e1c0e882271e9e309c3be4b8781d20bd41888d9f019202bc1d4811501a6063441c864d0b8e200a44dcd2311161f9c1b987930d7a226c5c389ff159215543be8e7101923114188822f0f362b5467a871b1e9d311635e81d1044e3d3c76786a6970f0dcc51784d2919f228417a8b0d141e272c56b83f7073e0d5421d8439061e367c1c983911de6064c16780b1038e231e069883310e61fe478b82688d070d740db87e705ea231434183f7073e0d5416d87c50872184c30b88bb0b26349c6cc80e9065e2a7a341c35d036e1f9c1c48acd0c2e1f145df83ef0d05231658688c115ad22761fb87c491371d145d848559a0a2ec2392c1b70aea0bd42d4889b0f3a23144c28983130e262475f892b1116349c6918d7b122e2b6c1c28725155a0d2c197832d01d207f459a89750f2627fc76581191b122caa392cb431142274c52a85a90aea0bd44a68fdd10aa311444e8725090227fc5778da51ee20ea45c344818aea13044ba8e01166a2cac3348d830e5e32cc342845f045e12043be88c70aa2233c2554c4596861d147be48559fba25345a189d314aa16a42ba82f51de631144ff8aef10aa36962aa864d19e7063468a4c4592ea380459a8f3b165523164e98a55142e15d417a87c50f8631cc309861d0b2603a46cc8aad06960cbc7de8fc31712228477988b71dbe2b6c1c28b43129a1e4c3a787451d962df4595887503a21a4c188866f1f9609a405883988e4b0d1c11881d10e4a1df244ec2d70efa15543988aef1c022caa1d3c2f5074e3f8244dc35d036e0fdc202879d15b6118c40747259656155439248559eb23dc2407c4051ff22ab2392ce0115dd1a0e1b98ef688c70db43f38aac836f1a0c53a846306ba1ebc3f881b706962aac1a38b1d0e4a203c58747258d0629d4231835d0f5e1fc40db834b068e10d46d241b7963a29d41d582f510aa06dc57f889b0bb22f944b8889f181a0e4c1c887c30e4a1f1242acb1d14ea0eac3d782f5113a2c3c730902d17ca10144bb8aab11160c3c4ce80c9207a2ca2341c4630d0628044dd8a3d14d60d6446285a910aa2bd47b68fed0812101c7eb48c599e63d7242ac57506b216a4638840910a91c961578ef08d071a0c1ac8e67068e118c3928a69101f3fe4816472586b24082341c4630b3a203c4c2888b19022f443c481c50d061af43928a671caa304c536472588c6203c4c18c4317ca167439281b7201638ba392c463101e260c6218be50b922614640889d0e49203e231880f13c2266c50e90070f861f1463986130c3a23143c48e550c7e36645c18be514be29bc4bb869b1da123167c783ab12c2310c5f285dd1f4d203e231859d101e06dc816900b15e521e66228be4836f21e474481b6901f0d7423187af0fe210d44078617113a40cc39289b71472402244ec575036e3e3c2ba81b71189203e2ba83ab111e0bd41c48a190f8a0fbc0db90330b922f944bb888b19020c3c064903888c7118c4c28c81101e29ac58e83591eed203e4078463113a2bfc5a3898311fe0bd4759900f161e15a42e28f4b12013ace231880f113a1e745a3489d930a320444e83590b3a3cb2407c80f20c2118c4c28c811d663c0453b4eb3901e185c82b879d20e1203e23189871af6261444582f506ba414c7598a75168e27445298b0f1d722ccc76a8aab1682203c365874705020e9c0e682d71b8a0c4c3be80c90aaa1cc45768c3316513b264398268901f294450989cf130623fc4c28d230fea2d0421a86cb0e8e3b2475b89011d3e203c33485c7104224f439f4ec98efe3c12407c989122e260c47f898512023a7c2da8ee30cea19cc0958129101e193275cca75130a2364693888b05ea0d743fa8b411d9241e475c89ff15da155483d8aab080a0cb419780e90b26165425185450c7605f408a80c9062207140e8822b16523e84266507b86d641de07c90771ded41e653a834706962aac07c8e951dee27fc83bc44702353ae65f48e951d713a7e2e58e9e9d7303a475c8aaa9b1303246c44eb388c62614640905306ba41c453987f51d6629bc3638b7110560d1c6cc80f91dee165420e90738a8a18ea759d0731d6541d641d8884a0e71af436f86d314ca2d7c536507188c6261464083590f12168436786e116621b8435e8eff15d53abe1cf8eaea0a7118c4c28c810f3a29dc5a38f0186b23c0275fc3551d7d3dc62878f709d931af43718a0316be2bb2231c2f508c62c7c5358b1d06b23b243098d991542414c8388b830b262b8c07486e5065e2e2c3c45071a0b22c5a764cb1b1a0a3d0a74fc1270b69118e76484631d3e2d1a833c2f5193a23fc18980d3001a04ac27b85ba9d07341474b44639d9228641ae84630fe22ab41b58e5394322ab47fc87c488c73b243e283f707de286474184631d921f141f787c11432))) (q (q (ReplayFast.packedGroup 6 0x227c47c8ea50a4e016c0678313038e07442cd84651476413a232c8f711923f1c47884650b01149e3e082f50756222c46283f7080e10242cd85d703a20c4c066857711e23f2c427904f032a149c32645d79476175c4fd4ea58f820bd446283f7080e102457e8d050e9a413c40f887510a23dec76887750c9923e62ef88f89d1327e450787470b3628244ba89f4989b28d42ec8eb894771d344fdcb271c022baa47cc5dd0bb23a643a68afc9037101c2048be51c8a17742ec85c9136628d44fc8afd0e6a1cb47628e9915ee1d343e08985130e348c40d8d7b129a1e4c700877d0dce2b7c1178af909521a9a467cbd11d4a3b2a242c0fb0f5e0d7424287f28c831e9c56a4485836e03ec1d587af05ea121430986170c8228ec1c287931b3227ec54f80c9080a0d2c82e830e8c83187430b83ab05ea233c47c8641069640347c7897712e2222c693889f061e0cbc1c980b101d6313481546418c36187430b861307560bd41c2906920ca19045f2897712e2222c44f8c0d07260e443e1874f0e8a021440f887b109623ec0978059027609a40e3831291f7002c05883a704d119064a6861320ca41a430d861d07560bd42e185dd0bbe19042c380c911f61f0c4c28987111635ec187831304621df247dc74f0e8e2df43c987350e5a3a245ce48f98c2e184c17a89cb149a3dcc6cc834b2022405a467c613080a3dcc38e8d990f4e2a9a462c02b005a0c4a33fc7351d3119260e3882c890b03ec1d581b705ea0d742428649070a19fc4c289831a4e310c4508be51c8a27bc2ee85c90e6a26dc51c8819108a23141c9902b118e233c54f48c79c0227fc83d48c58b920fbc20288c68cff1f1450c83ef0cfe19243e0874d0f8a101c2048d05143206dc07d8485070a10d42ba83ab0f0e23144bb897112f6222c44f891711f23ae42d2c81f209e23ec43a85a51da241ba75cc0a3013e193247cc3ef0b92231e77b8a9e918b2f9472285dd0b921cd44db8a391d3119260db80fb090a2c341c2902d07de10144624485836e15d407d83ab118e26144c18987111623646918c43114235ec5f28e450b86177447c87350e5a0e14324803f131a276c0048039140a207443388cb13ea12142aa86e3099919261d587350e3a2f942ee85c31c8a0bd475c90190722161c0648313046a08c42e1858701920c4c0e3802d1dbe19243be4edf8e9e09a443d88211d7f1e9c5244eb987561cd45f285c31c8a0bd41f78409080a101c75c85871d8a03241878313046a08c43be874d0e8e3afa762c0a31cb123e617a89cb149a0e142c380c9074e0c3c1898821046a08a40e8893d164e1cec67a8f490f25231e3e28a1907de0e144638ef713d1231e50c83850f8a101c20483ef0f8210d43c388c71a0a1d343a38ebf12ee25c44bd888b113e245c47c8ef7144923e6203840907de15d41d5904f104a21d447c8ec50bbe1694768c05905ea050409c83131d970e5c0e382689d8b209447c857520de3b142d2c64d0aaa1692762c5c30bba161c75c80c9074e2e7275fc79317ca39142ee87350e5a3ae474d86e71dee2a8a75ccef713453ace3968ae49d1326fc37389c2970f1cb459148c78f8a0fbc50c88c59dee2aa244dc0c92045220e373879289031cb43a38b2281f706dc17a835d01f629dc50e89e10fce298c1fb839f0902299c44186130c2e186c6cc859314be03a41a48fbd065e327445088991f1a3bac4c587c291071f9c531839f07ee29cc4f0899b143a0bd43e28983114223fc1c8888314d215a42e282631e4d220e53183f713c2266c50e85a911060d1c1a48a5f1b3203e444d863513fe046408d8155034d220e17a839f07ee1f144c188a10722262c40689851116367c73782851105226e1b980f91d2a38042ca8a6f14da128c6c1448181f629dc240861720ad12062ba80fb06ba06dc53b87e714c60fdc4f0899b0f8a26144c1888b0f3a29a42408a5f06e6366477b80f90b2a10bc839448185ea0e7c1fb88a1072604ac0938391069234b46cf830f055606cc14288c681f706dc1ae848111362c0407d87f288c70dcc3c940fb968603ec4c28d23170e184c4628b430b22128c25b8b350d961d1c4ac86a7165607f42318e00970f26144628385170e394c59a8ed5155a38045958ecf1b05394e1c28974970f348c1f78405155a25d459a8e0101f22cac1a181f3196503ee5a180fb0c263f745568591170a1d1c59a84b7118927563768caa81f72d0c3e28a190f820fbc55684630e821d1c59a80fb118b166c57740fb94ae275437686b30d6a12c425a8219043625047c380fb067d226e17a87e70f3a231444d83f7073e0d5416d8439117622e445b888b114230341878d9f1de60e4c3e287c318e604ec0e3816f0c2e1d3c3a289fd14723e0c5be489b85ea2b2c56686170ad2171444d8985130623c447f85b30e162ec244dc61707121f045df874715a60dcc44d48c585ea2bf45868a0f1396293456b88c50c2e15a42e283f7073e260c45088ff0722098c75548cf86960cba44dc9751e99203e0f98bd48e4b399454c45d796fa207c2eb88511ef51a0e0e28d3889030bd42ba87250d06285c4e98b110c2e120456d83f7073e0d543e289851306262c44588a1101a367c1878ef307220e4c21c81c7024e04ac16788c689031c943418b110c2e06dc2ba835d16860e1444d89851312222c69389170902) (ReplayFast.packedGroup 6 0x29e42428b4907562c8417a8bd1061e03241158b030bb22f944bb897d1a4e20342cd8af11c020e141b98bd515b908ae1d582f5061e03245e881c514f212145a48b21117e2bc45b186130c8a18fc2c48be508ee25dc6cc85931a4e23642c88aaf01d2128c198822d045613325b1ca79090a2d245e881c5117e27fc3d78b630fe52f565578dcb07e23cca5b1c48516922f440e283ab05ea0c3c06488bf15e22c845a2855520462f941c2811d12f60634467c9170c9922fe3798c12890b2c841ac859d16c5032e02e8a7906ba2d2c46787e715ba2d141cf835505b6121459080cb14f21f9c56e8b4505b60d541cf88bf193a22e43238440917f2c840658a790fce2b745a282db06aa0e7c17a830f1b3e03243228dcb1176349c46c88bf1606166c57886f31c020dcc55783f112ba399459b81f317c122fe3098a790b1211dc24b85910b262bc425180e90dc613341158d99203d032e53c87e715ba2d1416d8355073e032c242cb2d03a225bc36b888d193a315c45c824112da110478c804919e62aba1f9c5f50b09032e53c87e715ba2d1416d839f01962c0c1f98c9d11723c64700846b8b362bc21f9c0cb160629e43f38add168a0b6c1aa839f05ea0c3c064859b1b962bc445d8e011a4e0dcc55783f1065a25740f98bd5166d032e53c87e715ba2d1416d8355073e032c64e88b912da110478c8aaf031a38044ff8d14819729e43f38add168a0b6c1aa839f14b2286c4eb82f5061e367c06481c7090a2c4c2c385c31b9622e445b88bf114223fc48b846b0326049c0658e9f0c9a0e4c2b7855107e60fd45bf446b86aa0e7c6cf81c705ea0c3c52c8a1b13ae31c42354dcb94f2296c2208f19031a0474700804e88d70d541cf846a98e315d450d89d70ae215bc400446b85ea230c2d988ef0b6a11ac0958509102d233e02e8b211692233c626c59d160528ee5af8af0919f01745a48b451696233c4638b2c919f017453c8359168a1b843c48961193a2c8417a85a11e2a2bc2463c79b0e362cfa3bcc0af01d5175e0e88ec30621149e153823e890b17d42c341b7a0da065a02ec05d06ba06dc2428b1f075629ac51e89bb14020bd43f98b1b0ef2233c57a8a3b0f8a31cc3e1874f070a31344bb89711116227c1c9816f16fa149c2b488f1118e175a626c74516322f942e787a7160928ee57a898318862f942e789358e3a3fac582454d83721532467c8cf0c2628ec1a589349477233c2ba83ab05ea1cb46388b1513f62f944b88c43181a3ef43e18aa11ec60db43c949fb85ea170c2d58587072603247b348f991160c3a467c575075628f44dd8a0105ea1f144c28983188622845f283ad07260e44399871d0e5a04fc485881d1042017c58a8819025616b441b887b11c623c40dc82690ff2020c3398b170dce1a2c0e29066918f07447f98fca905b208443d83ab05ea233a33fc887184a30344be87c117ca1d342f085e30cfd206e3398f0c8ef306dc1ae805d090a1fcc2028aa106da2c6c58f872d118e2c52388c72d1629175e58a8f630f2512165358a3d14020bd41c487e7159e2c6c1fb839f06aa372c45d88b9116e222c4508c0d1de6367c1c983910f8a0e9e63987c3038e05bc15780fb96fa1d1433d405d836e03ec02e83a714ce17645f28971181a12143e185d714e519266cc8a5e8baf1d04533874714de27542cd8a64890b101452f8a731fba1f042cd87410e8e29944ea8a6e874f017407d848514e640b453485d70f861d141d345d7933628741d582f5130a260c4458c4311422f94722839307220eb42e185dd0e3a1cb440e88031042216c425887b0bae04bc00580b103ae0c4a2ebc07f04d2161c0d69004890b06dc02e80fb080a0fdc52f8a6306da29cc7ee8793090a2f944b88c0d0f821d1c53786e70b4b1cb4536448594e61724232ca690e3a0e9e3d38a7080bb03ec0db835d090a017481683ab05ea0e9c309861d0c3611942ec8be512ee25c46218d27181a1f0c2d2852720d20d2c7de45a5807600f419a90648a4f0bd44b8889f07220abc1c9897711162314042881f16fa21ec4258ff50ada3f1c09781c71fc911961d38613205a2bcc7fb834b1f1e404a1d3c7c51306310c5f285d91c5e2bf438e87a715f50e3e34586910de6126a16bcb7917c901763d787f3080a0174309838505ae3fdc8349065080a184c7b982f507562f944bb888b12e2227c4bc8d7b0f7e0e3c1d3873505ea2f944b8889f07561024067861b209e211c30b80cd025e0e5c4bb888b118a20b40dc857711e10e9e189823504620744322859b0efa27ea1c7c2f50756231430b8bd1061e3bcc7c6864885af17647fb426196f20c3a02ec3ab070a206c4b8897b181a245c3e08c4d04c217247448971181a1f0417a8977111623144bd89171186227c1fb840708121e1c16b85690b363a7c1c788f10b66175c51d846b0e220174735904e85af1f0444583f7080e102457e8d050e9a1692130c81b12e230343e08e89103625ec48b8c4d12e230343e0889f12ee222c66483f7080e101420483ab05ea119402c805d039a0e9c47c8527019a166c752904f100a20a4837884711d62054431864d025e012c2ac83970e8e0b5c3bc8261040e08ea752c74d0eb62aa45758e951661149e20283ef0a4d23e620283ef0bb2149e77b8a9c88cb206c4bd8917189a25c460687c105ea0eac4bb888b118a)) (q (ReplayFast.packedGroup 6 0x1e6c59d8eb71666415425b86e90d6e0b1c3b786270abe1992775c5ef0c4a1982771c55700be23aa2e6c5bb0b6604ac09385cd172132260d28a511426273c17a863d1652280c0e8866d0cd219bc3978b95068e0d2c6a58731173a2064409886111d21fe402580cd19120c4c166839d0476115410383ef0106155c1684d4b85ea0ea47f24b9585ea3bcc7c68311172a20623fec4c105ea0d6437089b912c2259c4af8c97193a315c6068bef0f8a28643e08d050e821d1c3a68d4b1bb239b481b81d11f5a0c442bd80cd1f5e1ff48274ed19cb23aa674b8e898e362ca2736d0551d51352e17a85fb1d5235d44e6c5d71e6910f65a08b4306b210f43e289851a4e32043c486bd0d9e2cc425b86b703e6399474a8aa8887b273452783ef080a2aa40d2836b08aa0f6c6108dc30ac2199a159c2f5024610f415987ef19e62fce5f98ed11a96284c5288ad907ee39b26a5c61305ea26e44af896b171220347448e6b1a953b6e2cf8aca9a9736646a58a989da333cc17a8b41141e272c5268ad715d60fdc1cf86e50f1225844af8c9d114230347798cd3061e0e4c1c88c730f86071c0b780b102760abc042881f16fa1fec43d884b04d23c5c0974bf399e62fcc7658ad910ab26e44af8c0d10a93b2e1fb8e6b1d733b5c3e24bf396822b5c57586e51e510ace4ff82f50fd2285c52a8b471686111c1ac896112be32744508b89181a3bcc75781a51a3a2ab4202832f1cca2e140fa8c7302e60acc3a280851cf221ec05b8bf29d5f111c4af8c0d13fe28645568b63834a347221ec123087a2d8c3f7872519e70d641aa8ad88e4b33cc74486131d721d043a287471d5e257c4b58b89101a39ac56984b70d76165c0f980f90e493ae63e189851316320440689b912893abe4dc8e969d13184c8284e6d928a0e7c1d3c8bb117222dc44588a1181a3bcc6cf8393074e0e42735c39f1df939662fd88669b972b2c4b78af69b072b344b78b0699e70bd431e8b41141e293456b835907ee0e7c679878912c2257c4b58c9d11423034406830f07260e4463987c3087605040b782af036d33ce5a0835915ae0fdc30982f50d7a1b3c5988cab096e1d042cb87c301d203e44c28d931551336e3678c7197062cc2269c80d09a52d8e3f48b43088e257c60689ef0f861d1c4d88b3493df184c2028f8a9363184c5c1443d887a1f144c2898b1116320440684470fd225141ac878906b21b84269494595b20e7c78144d396823abc56b443d87ee10f44c28c81088e1fa456c8e6913722b5a223cb4716860d644dc443d87ee10f456d885515ad10f63e08741080e101420483ef09820bd43f48a1714aa2d1c5a18aad06b21b843a3874d0f122cd4414896112ce20544318c9d18ae012c0d2836b1dda0b34228839d111e0c3c59580c90dd2045c35a86b301e20864258894086bb192c21d412388be048c3d780cb152a28844f2899f150e29741ae87f3151e111c30986170c3a186c54284d315021b8c2aa89b105a220944a28971181a1f0c3a28ffc85a31d3c168843c9363184c2028d9914f5251639a88310e662062418c5df075e1eca269c5910b26128c25b84b3095e2a2c365874709a61f0c4c28d2312b21a9c54481fd1e163802269c3ef080a29ec1b6810101fe410c831891c888f0d7409187af0fe6032c547845f152a297426984c10dc627fc41887c5130a349c69189450e5a2a241c287930dce2a2c22386a70d46128c3c0859501d203e419a8a7a888f0e140f981fd14f603e468a84470685251654787c51306310c3a28747151a2a2c1c287930dce1e9c4f7483181962a542028a7b07de048c22f835d0f5e1fcc2a9c36d1ded134e54089450f8a2614693855314f626c454581fd0e5a20c426949b192ea203c418c34706da20c24a2c40514f6154e1b6872d09a73804544445f82461ebc3f6835c8457101c20488051d322514395875e8247032c54a8a8706ba2a4c11587e7151e2d8c091443d9afa1f0a091ca5d14fe0b6c1fb8a870f8a261c6bd8553136229fc1a78a7b068e2a1c1fb82db0f8a262c40689871af6260c45089851a4624ac51089e5133e2a044ba8e01129a2a2c544874703ee360c334872f19661df411487311eca117c2698a830246064421e83a310323d5c3fc830311e1048e2a881fb1cb23c341d1812306060e4a269ca811446134a2a9c3f70f8a261c6bd8a5d05b6154c4d8c6e30aaa31c43be455387ee1f144c5880d14ba0b6c21f819108720e841d189871af626146648a2113ca267c5408c710aa61b2c545897513620bec4078d2c8aa71df42a98e59173a204c025823f03f207ec4d88975151533663978b9c8457032c5498a87152208ac2ce8a829973128c66d41f78cea07dc3514c718e8a3cfa115c0cb152229741158a890db631c478e80cb152229741158a890db631c45438a9512be30345b18edb152931c60658a95150e297453f8f2916c7185c3ce8a848457032c548822b068e3364734422b81962a4454a8a8714ba2f745488a8710ce17d45428e6d0c2e1e244af8c0d0f822a3c3a38d751515032e1ae805d01962d1411584858e5a2cb2115ca79090a2d2411583471c0227fc5b14bd58b362c825b1c35515ba0d2c557834720ed24562238ef691b32454326422b94f208ac596899d184a25f45f28cb90f4e3942115c22b184a25f45f28e51168a1c743d38b3e8457) (ReplayFast.packedGroup 6 0x308c45b495d85ea20ae3f2882a86bf2b346c183f71cd62f8c45b835f16110b3e56b8355073e0fdc5268a0f05ea1e74586861f0c420b3c4438c9d113e303445c839107261f0c21c85b1055e0b544778b7d0e2606e433d42cf8fca0d541cf8a4d1396283c17a896f1b3e0c3c59381c717c620ac5988afd0ad203347488aa912ba07f41678e6516fa224c3fd867312011e563f581a5070a198433287950a32135429c85629a671344237849c85a32df482782d098d317ac2c349cd9546206e3cd871b154d15ee0dd81230af6206c5a18be715b5206e40d8be7139a2ec6568871b17612fce33086670a76158a4e6cbe70fca19f442989cc97cf0d5476549cd9ea21e32429c7e51d2120ae2fd8ee090371f9456b83f7073e0d5463487c5164e26144c5888b1a4620346cf84390466089c3c686e7166233d4755457b837610f409144478fd62f8a21ec7eb1cf906ee091863d037629dc53a8a73087a298c73483f7088e1f0c3a28f26888f0e7c17a89851306262c4458c8111422034669830f16d20e441c9843b035a0a1409d816303ae065c429885c887b06ec53a8a7702461fa421e8a65088e184c4e6859f14cd111e53a8a7314ca1b7c4ff8b63105510f60dd8a77024629cc53a82f5088e184c3ce8a69087a39643cd8a6714e215a42c884a3096e29bc363881a888f29cc17a8123088e299c2bd843c8e4b18ac3138f868af71e6c3ce8a7114d215a475b8a6f20aa12dc37486b7058e37943b744479cb210f63cd83a994da0e9e38d8a70837710f40dd8cf30e4a33cc17a8bf285670e9c73541bb887a27fc15982f5024606ec1d48b47088e3abc1ac895f0c262e240d28b630cc219945568519080a0cbc2b180e90a72165a1d4c9ff02460ea4309857b139a2f9c57f4cd99de63e3466c4be79cda294450989cf05ea1e6c3ce8b3b161e187c310856917ce26144c1888b1f2623c445087211f1a19e438f8e99173a20743ff8b7d025609941cc4be78e8a2e146a049cd8bf623b60d286608af727fc1ac89b912be30345f3857b0e8a2e1438d8b63154515ee1ac86e11372259c62b8be711da258464e89cd0af6167c1ac89b912c232744e68dd88ffb074411e457b85ea32745f78c9713ea2b9456f81d10e5e0c442bd87fd120127361ac82f50bf627325f3c3591372257c6068ea90e8a2e145f38eeb1a653bc605180a10ef93bae2cf8b63153934ce5b18a9a97cf15d440386131a662f9a754c6131d521e6c768cae90b3e2bea754c5fb1d52029c05586629d531e6c4e48be69d2f101c741c74f0f8523b67d681d114810ea609188ed07522ca438d812311da3a5a736c34b1a832d8c55543a98f362cec390879b1676341438f879d161e0bd44c18f1711fe22844c28a511426273c6a08e6d15fe15a447886790752173440c8e990e2a1fe409583989cdb294c4e88be69a83294c4e8879d161e1e6c59d8a511426273c2788be715fe15a42e6867911e12f9e2fd8efa972b2e541cc43a985ea0ea40938397172b1c542dd48ed93fe1e6c47649ef8b3e2b92476c3591372257c6068b6319dd175e2eb8d32900f00cc01b89b50bf616322ebc0a70156201c33341bb96822d0c57583590dca1e244b08c9d0bae06ec593835905ea074418880c9191221562cf8afc8ffb19b43378b9483770d6457586e50f1225844af8c0d12d2259c52689cb141e1e6c3ce8b39161a187c31081bb16621e74586879b1672184c52689cb141e0bd42c9859101d212f43fe8afd0ad202fc7b789008ffb17ec2c2865d0932158a2ebcb4106b22bac372878912be30344ff8a1916c62aa221ec123087a33cc2eb872596862b6c22383f718f239aa2ebccf30e4a33cc2eb8b411d962b622ebccf309a63b2c42a44d399e62b5c1fb8f290f8a26144c5888b09a510f617a8123087a184c3fe85d7168e3aa472c879b0f3a2bfc59d8b0f0b2215a42518be7096e2ccc40dc67111da2ecc67d45d78c260d644dc895f181a175c4f787c30e8e3e122ebc3591372258464e8f5505ea2fbc4b38c57192e1b8426081230bae3e3440d8d4103a21cbc7d68311173a15ec4098901009619b4337823d007a2e526a0c359137225842eb82f512be3034260879d160e15a4480879b164a1d143388b85206d336e01a80370d21206e091861305ea1b841ac89b912c2259c4af8c0d193a2fbc2eb8bb319b615a448086210c3e25a43cd85930b2203a425184b709661dac05f881b0ce229145048f6e903739b45058a490e8e206c35340bf8ad20bd4066812b017d34ce05380ab0cc9336e3cd879d16161d142c884a3096e350458445d786b226e44b38961193a1b8417a85d703a20c440648c890f3637d2644c5fb0b0d175e64482f5193a2fbc3098af7140a29045c185d71e6a2c8c30f86210375322617a8c9d17de184c644861f0c4239643cd8afb0b2228d425b8af913f206ea408c8251022012a2ebc5fb0f3a175c5834c899cb21e7457947fd8c262d045a183590ffa258466d87888ffb0bd464b87fd15fa1e6c59c879d0b222c3425b856912aa2cc23fec5fb1cb216145c18b2708ee34cc598443d89820acc091843d0ffa285c52a8b47088e0d64370896712be315c60687c514321f041f78409080e2ab43a3874d10522054431804b034a0dac7e28eec8ffb130417a81230ffa069474189851992222c7688aff1dd62c3c2b488f11912))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222c44f88c3181a2f441878ef30f8234140e3874d16fa21d41348397027602c45ce8f830ff6174c77a84ec8ee328b407d8a24816b0eac38e873317ca1cd45f38405128a229c20382f50ee23a6440188210e9a20e443d87c1130a260c44588a117a20c3c41681c7016a173c0694945934603ec4d548a793e203ec4f44771880e101420482f51eb204fc446888718ae227c60683970f821d1c3a687770ee61dc4134887b10ee308c0424771838e06cc11c467b87560bd431e8a0f1396293430a87c5130a260c62188a117ca0eb41c883930cf608b61aa834b045919ee09f850f104224f440e888b07560bd44ce8bd1061e1cec0e380b10e1a1ffc79b8f931215185620283f7045b2aa456b80fb8fd62fb2027c2b30246013c11687710c263f8c638822d0ee2294450989cf07560bd430a861f0c4216ac4bb89711116227c6068bd11de60e4474b87c3038e03ea2d5c6210c3e0eac17a8be50e6a16ac2e985d507262e744538b7d13163a5a30ac22d0ee2294450989cf07560bd4587861512ee25c44458cd9061e2bfc0648c688c2b08b43b88a511426273c1d582f50c7a2f9480e87330bc6336445b8887128a0c3c06481a50c2a05bc0b98393114619ec6938faa8c2b0eac17a8ff11fb6185474b4cd987560bd444f8c0d07263a5c639816f1fdd31c611687710c2610147d14c258e3a2cea3b8c3ab05ea0d6437089b912c2259c4af8c43193a22846bd8c0d17ca1cd4462830d1d2e3d64399871d038e1dc41c883930f8640fc0b78fdb1dbe28e23b8cf5905ea0eac46287bf1de2206441688730b563f521afc3910e121f0a116cb4106b229344e58a0f07560bd431e8771045a221c612889f181a25f41c883930f862f94157816f0b563fc480e422d96821dc41ac83ab111e2c9c5268a0f0c260bd418780c906be2bf47b9835907560bd4186822d07560d6417a830f019a1f0c6398c7117ca25dc6938fba98e30d645b2c2f5075627ce2be830e86bf0d641af477186b2184c3b88c2512d61e2437286cf18e22baa3b8c3f715ae1014554835907560bd4389c30f09a70324115404f8566013c67984d317ce1dc456c8a2d1372257c60687c519b21f02269c4d3168108ae0d2867a809f0acc1d582f5024608ac38987c5130a260c4458c81188622845f2873507220e4c399872d0e3a27cc1ac834b14a62ca45558e6d034a03e4027867b1932032458783130b9e07145b28afe93e704fc17a83ab118a2f4418789b9038e2944415c819100621cc41c826900fe3f6c2e7857a8e270fbc2028fd3080e0eac17a877117de0c3c77980c90e2626144c18c81188622844dc8be514a2170c7ac87330e3a20b42e785348e270bd41d58771061e0324203840508121f04682874713e6294438989b910562584621902493e71d1c3a0840519b227cc5558b3320aa35064ff8b6299b31d343a38ef305ea2fbc20384050dc226e44b089671886315c5f28f590e661ddc40e8e991847218c01c8eec9763178c2f08e9890f3174c2ea8e989057294451a89b90b9e21e2389cbd1038e3bcc52887131372081c4b0882b10c1210e453897c90570bd41d5830f188622845f28f591f051dc64438c25181a25f44b587c50f8234145f2873513721d3459d8733139e284c5288e990baa1e9c5874713813a028452886e113722ffc11f457b8256049c069422b9682283c4e58a4d06b215ec57e8713110e3094606897d12d61f1450c87c117ca1e242f185e10dca1b3c752822a8e270d641d582f517a20c3c06481a50cf62aa42028a19045b26146938c811cca08b43c4467b86d61dc22bdc3590756223c59382f50af60c3c064835f8b0e16242e1849717ca2bac4bb86e506bd15ee1ac8c2512d61e2437286cf15d635d4598435f99021e22159c12303760acc53b8a7306be184c3f289e1143a0bd431e857b14c61e741fb839f086e29a430f86211846299c2b48713110e327444f8c0d11de22e41c88e970f8606e421c8b7d0e8a0b6433d4713873e0fdc4f08a1d05ea0c3c7c680cd1d22297c3898d271cf20cbc3e180eb1316210c406881f05a610e2389c3f71176261421d8e97036d15ee3f282f50f362fb45388a5f0e8a10143e189851a4e361421b832e86bf29cc1af8a63073e0fdc17a87c5130622841c9898b101a2614693888b0fca18f421b830f087604ec0588163032e3a444268a5f107a03ac197435f8fca1e6c5388d05130a349c44582f517da297c2028c410f220d1c19780e9193229a41af8a670ad23adc4788a6f0cd61b9c536435f8fca1e441a3882a859f1c6c53642b383760bd4091857b087a0b3c50b8a5516862b6c1fb839f06aa0aca167c2cf0fca1e7421b835f193a22e44ae87131761308e3f285fb1912164c081866092bb0fdc73547138fca2f8c3ce843706be221c6068ad30e8e3a446ea435f8fca0bd41af861f0c421c4c4ae8dcb18460fdc1cf896f1cd60c3c5028a41117622dc0668d27181a3a443e18e791545308e17a8bef145a27c456881d119b20c4441f8b7d209e03340758e971d2226146c98a9892bb0bd44ae839f061e0324644495d95a2362464447138c42187c77987e505ea2f8c4ae8c230ad235041fb839f1cd6367c45d88b9116e071c47888a1181a0e4474b87c30e261d1c1348a09148a3e026a0cbe315a61d1c7488dc115323b4c6ea4c2395962be41fb8e6b0e8e) (ReplayFast.packedGroup 6 0xec41864ea9881639043e14ea5802e005400985c30bb239b66d089569cd716746d44dd9831a03a401980310229372e1fe832c9b5336a44ab4d9380ce00cc0188cd89b1319b433787f89b070e1c3c84d4b806600c47384d1b85b625b2683c7eb193d336608e811918e305e40d34c5d8e5a0092611c47f08f62e425fdc0250e5a27025fcc72d17cf1a444e04bdf91de25c25e2c7d90f212ede0be81a697630dfc5ccc0e306352d961ef83e100e11e161f8832f11321e124fdc1d114f126761d28e8092bb0b6c370877c929b1e0418649458cde0bdc48048fd86ce0cf247dc03f173a229a472c377105d23163f08e7c914f14bc447c17516f921d619782b1066121662c3858902be3172416ce57178920ae37b804d09c91e563388b988ee31b6c3c447138bf6197233fc01b003a010a33dc1a50239192630f8cce8c2b0d6444745ab9886327481345a785ea0eac76e44d39a362f92263c7a70a021702232c5950a8a3342168c6cf0f110ace30f87c0846b15a42da41b992c21e22040c1230566013c539808113c2266c50e83ab05ea06e411a8a7505a21f1474b87c318e61d143a38a7114de131c4bb89711116227c1c8839302de207c0428b7d109621ec2768bd10626352c1a380cd025e15a44788fcb110629b2168c98318862f942e78464846b06e44f08a1d07560bd411a85a712ee25c44458c81113e30341c883931d2e1f0c639816f0e8a2df442c887505a213b47348e6709a60c4a2d3c61313c2266c50e83ab05ea2f9439a85e10bc62e742d3888b209627ca2d3c8a3130a0e4c74b8c7302de2df22a7cbb7061d08d60dc899b143a0eac17a87c5130a260c4458c81188622845f287350722173c2f085e314d2208442e82d1045a399a0dcc9e1133628741d582f50c7a06e411a89831d2e1f0c639874514e2131c4bb89711116227c1c8839302de207c042883910f613b418980b10276034a276c1ad050a09a2263c9e1133628742d587a714d106e64cd8a1d07560bd40dc87c485a32da418681ad050a075a0dcc9851306222c62188a117ca1cd41c883930e661cb409f88031042242c41c885d0b5a23c40dc81d7046315ec1894081880a0fdc52f8a6301f608c404042af8da629b2118c613080a1922116c6251b3102d60d881d6810329d45398fd907ee298c2028a5f13c2266c50e83ab05ea0204533867f0e2502061d582f5010225dc4458c81061a1e245b481c50d7a1b7c5368c1314c902064f0899b143a0eac17a8be50e6a1cb453680810f8226144458c81061a1e240e2902e81031ccc3a687731d321e245db8f58809f0acc091804f016a08b4118808106aa0d2c309843d1fd108d61d582f5188622845f287350b560e4c399813f121502061578235098e0eac17a808105a208d4263854f110e13b22a7cbe50bc61cd42f0882110f60eac38e85cf05ea227c6068cd907223a5c003826889db08d45b28be48103020403e80830c3e3fc211ac4c7055e08d2263c78705ea341c5f78323193a251445c895c855f1cb452082af148a2f8c37387eb145a257445d888b06bf3b345e842af8d961d1c5ef8ef0846b0eac17a863d046a0abc168c97712e225f44458d27113e30344068bd11de60e441c98e970f8625740e3816f0e8a09a443d808500760cbc45342af87562f9480e85ab13f627e211ac61f18e603b480e4231816a184c2c88d990f2a3702116c0b50c2a29344e58a0f046208b41d582f5046a25dc4b8888b113e30345e8830f1de60e441c987c318e6071c066816f055e20a404287ff10f63e7a11ac3ab05ea2f942f085e317f220845ce893d046a1cec4ce8887113e30341c883930f8631cc0b782af16f908d617a823511163e4c18780cd102d08d6451898506bd08c61168afd149a272c50783ab05ea18f4118897712e2222c44f8c0d17a20c3c779839107261f0c63981c7019202c40b782af105202143ff8c6910f62c3413485b11f2108c657e8a4d13960eac5f289fb203902d61d582f50c7a19ec5f380b50f8a26144c1888b1a46310c45088c517ca1cd41c883930e661cb438e813f0a9e200c4108b9d103208c4425887b11d20d2c45382350b9e13b42d382691eae01fc3a782ab11e204bc00688e50d961a9c16884c70aad169e44581c703720c4c2bc88f089db020404188fb025d08d65f3834b114e04fc2a788191a460bd431e84ed12161b2c3a381f70469153e039807500ee28b43b88a410fd63b545f18e9a8463222c17a83ab061e2f440e3813f118a20aa05ac67b046225c460687c10e8e02d45f3872d09d908c605a8347080e10145f383ab05ea2f9439a87330e5a1c7445389450ee208c42ea8879104220643a6887b0f82253427689851306348c45081f704d20e5c11ac12b0b5a1fe433988f084632f9c20283ab0e5a1dc44a288a70e3a1ccc39a8be5016a101c20482350bc62ec433f88031042212c43d874d0f82261c6bd898311422614691834717ce0bd44a684ed03ee09a41cb812f019a0c4c11482310d4e148c3be423597ce1dc44a288a7068e0bd431e890b029204fc4a684ed0e8e1f044c289831116348c450831303ee0e5c11a8bfa89db0d1c2768f52846b08c40e382350f0e0bd431e874d0f82260c4c388a11af60e5c3be82690a9e21ec47e85a689db1e4c3f58f4e816b101c202840917ce0eac17a88a7128a1dc405a897712e2)) (q (ReplayFast.packedGroup 6 0x1a044a649bd880a2e14196874118dd26b617983490659268652e8a8b14f62a3c53f8e8114f920b616c8b9e8027004c416499780262d92392c0130e4919fe009867e90b3004c42c495780263ec2492c0131f0d247e0098fb2811f004c047408d80260232021c0130085011600980449233004c70240478026011a447c01313bd195e0098dc48aff004c6e144e380263082048c013174901c6009807080830e74189403380661f743f48013011a010c02380910f3a18ec2cc403386ee00cc1ec8c950026011c047804101320c6418d829902ba0bac6e18dc500e209340f5892512ae263c28c84e30b36247a019c013008a010c32b8341002615fc046808f0065195e009857f011a023c1b080328aff0f641bb8452806f055422b40338f321e7c2194031869a0bcc6e38788804f1494447402586d2104c6ed401783960bdc188401586d20d0a009c025002626841b28bf88027004c1a38bf88027009401b80330062005c00a80131b52265c491859f0b3a247c4de80f9022a009c4e284b70b2e195c270402799b6270400b80150026265c4918da9004a352c1b789190db60744018859d137a2d8c4d6878912c2325c013857f1ec9265e012837317f10b5e16b8bd093231f943c641d38762074c18a402799b627040e88c97193a3d9418a831105220ecc66d89c1132e009c286847b132220626f3c6210f89376608083449b431d443e149919322009c17c82f70ff1364e2008b9e97f3352c0124be78ce619d43ff4b9182ce05a43e242ed85760bb2506c36b1bcd27ce162821e93b324bc3be49d186da30624dac2c7043d269662188b8921f0694228468f833a197a152c2b105490f3e0da81ab06190a96152843881970bfc2b6890080cf02bc5c8403581a21602012c013002a005c03389a1134a032c17d890f006a00944a04035806600d41e7831e804b2fe401240cb802e0054009868f134a032c4d683f1121e0ff43d289d88d1f1a3c03389a1068e2832347c067134200cc01a89b5113225ac34789f313a126d600b8015002626d445d8c8117ce248c347c067134200cc00b8015002600d418e837b12321e2436d868f13812f9e03389a1006600d44f9c37f063927262e787b2936b269419780671342032c4d68033006a0c7c1ce8dd8923b0b6c2e6c5550ef90a2e1d8830d051610e2034c5d917c9019e06585cd00d203dc0338033006222d608a8bb70b251c562ec8c9a80d3004c00a80170e2a250406589ad134a01a44ec83fd0b9a26f403381a705e60d240198031022a03a41978d27130a1f1430b879d11691c5606589ad134a01a44ec83fd0b9a0ed448e87b31b2a25f440687149353216c0eb48078a5e1a8238ac0cb135a26941a48dd880d3032c2e68067034e26f44d282f3135a0d240198031002e005400987990f4601a44a089b5076a17644038e6b193627444bb897d1116349c4068d93022a0c3421c838701d22464113832a8b9b1c544ec85cd100f032c4d689a5002e005400983f11e0117364d282f3019626b41a48013002a005c2e68941076a1c544ec8c2b01d20cbc6ca88930b8632746d089f313691e1645c8c4319351c5606589ad0026005400b85cd12820ed44d282f30692265c4c8803300620ff438a832f01d204540c6843b117622dc4458c0d061e1f0c6398e6d015e39e238ac3b5132e264401388931a4e310c64e88bb130a326c1868f0508761f143e18c73051e143c0a282a902d22e7a2e6c79913b2004c00b80150f0a189445a88070ad2184c06589ad134a0ff41798349132e2644013879f0f3626a44e4839f1f7a327445088ff1e2e24046cf83910cf20a1438a85cc8f0b032c4d689a5100e004c00b801505e60d2401b80350f3e1e6c3ce85931352272445a80e90ad21e143358be69e33218c1024f15876a0ff41798349130a262c785c88b1a4e2034186832d044e3c161da84388ae707342b94ef387663dfa66bc34907e2335a775c7450f853ba63e28c7312213a960748c2a915725dc64d40cb819622ac66d89c092431d5c412468f806e00d435e868e9157005c00a8013124222aa736c40d065e05cc3e24bfb816204b2490c017002a004c39187a91241247675289bc91571e7c4a041bb8782200c45540cb9de626a40658bfb13b2005c00a801312462504775891d1b5216744de81a5006600c408e8381037536a600a8013002e36a25fdc013002a005c06589410afb1f9c73e40cb9352032c4d28ef30afa3c144d0467b880a0bec6068b891dd228622bec9d9080a0bec4cb8991004e0eac33d857d061e221c4458c0d1712227c4bb87c3143231cc1978e4107260eb45f28173104a143c09f88188afb0eac20282fb132e26442be8be5192225dc4b88d27181a227c1978c73072602bc0b58e788afb005c00a80130b8615f4736467b806600c41a3867a81973bcc4d48017002a004c4de8f05123a032c73589d10706388c5fd4f05806600d41bb831c88870c74221831e9e0722641984e6b802e00540098e6a9e031e944874efb900622ac1df4ef38026005c00a87a113921e644a08037006a1a4439189c09ddb23bc4af4c5f83fa0d4c62f89b89dd700cc01a83d9063d3b863a1867118613b7e15e82ea9cdf0fd47374e3d881238f265ec74d197937666ec843a9dab10fc0a184389da7083c20d83429d97196408a4bf9806e00d45fc4eaf83a6) (ReplayFast.packedGroup 6 0x330451140a797b228dc0308a3f1a9234ba04dc09b14a628bc1c2809b1d0a294a04dc0991466331c521809b143e1bdc05340a997b2355a04dc09b014f331c5218099146601845c78a3e813734fc112878700c2293c04d845f145635fc3cf8a5681373d546638a43013228cc527808b0112021c69f904306b21ba452389b912be2e244b08c9d145e02a405380a506d6289c0fe82f306620cb407483ef0136295c3ee8457073a3e1a04dccc7148602645198a4f011602240438d3f20860d643748a4700c228fc4dc895f171228bc7aa836b144e0bcc0fe8331065a05c43de89671766258464e8c430d7a277404d89950e6a30cc39988b118be1a9c3398e4500be2e7446a88af0956020c2084c33811602240438d3f20860bd404c8a33198e290c0308a3f07562f942ce830f0b8628dc0648c329eab34fc0328f549d0b331c52180991c0228ca032c065013228cc6638867148535162028e6497b3331c521809917b134fe04c8a33198e290c7c18a531a330dfc7004a4b876a288e1a48d3e8fb7172462c40998fb61304030808701163dc468c8a53013233445118a570f3a18ec2c84a239ee2296c68c8a53149e3eac0308a3f1ece28bc044808701161c7452587a70f523a1451583f7205a35145114099998e290c3ed8fab09223dc47b380610112021c04580650dce1a2c7d887f30f361e743b7863b0d6a06f47c880989f63331c5f18a429ee33dc43d08a4a9ee3293c38e8f709ecf3ec45278f6714961c742be8a569ecf1f6c7dd84c101163f146688f669f8b3ec46638a431f871b9c7e0c3850f253eee4628fb09f671f8464f45d79b8a175a7d8cd1914a53ebe07c836506813eae51b80610b3628fa3edc061147e01942c287da9a33018468c4c6b8c3631aa7d3c3a51a353e9637a8f8e9f47186c6674fa181c63e7e1bd831c9abf0ed46af4f9d83d60dd418c4f918b0e03042c94f8f870e1e4a7c5c3fd1359309e0f98c269e071a9c1798f03126d3e1e18780c9022932ee07c8cba9f0b038c2c54f8380c228fc2ce80651e5228da7c0c0e3063d3dfe105833c9efb007c0734cf987e233e27bdc43b08820a9c16f4f77804612827b9c2f306613dc63cc8a569edf1d743e182b11e6d324e1988c93047936466918d909edb35343e14f6780c2021c04585910f4e18ea7aecc9d06293d3e5ce8f419026012a79bc6690d453cb60de81f09c230d6c3b84d9d8e5e209476a8baa9a770ff433486c503fa37343514cc7998e34ea6c5c747149d35560fe89329aa7185c5fa4d3588e612fa3edc59b146d17be3788caa8baf1d3c3be4061949e018451b85d714661f6c4338a430bde362a479c1450875175e4798d350bde10d42eb8f4f0fdd34d62f78a5711e6354c51583a50bae1f6c0308a370156029c3ef865f14b6184c2c38d49144e28644c2888b1a6a289c04480870116038c1a490429aa7293c2f78d7f14ad34d60458089010e018451b8d4520861f6c7ce858705e63842698c3b51a130bcc18748f38bae1f6c0308a370156029c0528a2f0fc61fac52d8a53149e1b7c32f861316c6289c6a9878912be30346828a191a1122562ea85d317391f6e0308a370bd62252030cd5500c228bc2f78a571e9e296c05580a7014a0224043808b0bae1fac5298a4f00ca167c32f8f3714662d8c3098e851a62289c2e785691b3a34d44798c0d0f821f6c3a08747148641545234d9d93ba026c0448087132a022c1a383770f12410c4b0895f05e6310c47f8c0d171239b43d987350b661f0479683bd1e8134d605580a7014a047408d80c90b1e34d42c04d558bde295c3998a4e91230ee4031c5e30f6501867a78a5b1b3a294c2f78a57086a15d405580a7014a0224043806300c2022c0328f370cbe3a1430985cf0ad23d746aa8bf50f8a289c1f783f701f20d94515811507da36e4073839b003e22427aec6130156029c052811d0236032407c858f144e167c5fa8a33130a138447b84770b0136767a78a5b1b3a0ff47ce4d9d814e3d3c52d80650156197c30987c51aab260c6218a4f0bde295c6ce8d549eab029c0528061023a046c7a9c0c101cd367605380650156197c2f78a570112021c04586251d0a173c62c8d9c9ea30d44199482d85a620b27a7c0ab014e0194314865e9e971a24348824f0e013d26373878e9e771d3c20587c29c9f0da46ed4d178eba1f0a3edcd3b0bdf02ac05385ef0bae1f943ed8a531c9e345a636c3f718d92dbe3758b6e9e6b0b6c220484d909a065a68bc7e9145e296c68b8f349e6f02ac05386250cbd17be2f788949e6b296c6638a430fd228bc52787c5130a320479a834706b60d5c50f8a2303d61edc18c4f359ab228cc69887889e670a3421c4249868a092419f4b8f971e355a798c9a508753cb6205874f0f913ca607185869e4f1a143c08310989f104c1b0806b1e3a053c0aa839b08a21ea415b8c4f06313c761b0831a9e030e9454b4e83952e2b1c6cb8abe9cd70d044f9833e9c0b0fc417d896d20be0e426e3c31907970f2c1e680709b8b0a9c7414c158dde30526e1c7b30e660ebc40c4dad920a26226d4c72d1545352e2b78f3099b7084435a4c95954e31be38e8aa898431f84629494f944e006c00c801d129d2fe65fc863f0f652fe64be880d1f492e963e18c7317220aa45be4b6595b62b146d68aac93bf032c17e87fe938b017c49f873a9383))) (q (q (ReplayFast.packedGroup 6 0xd14848858f1c6d427e39989dca13b1c7459a509b841e0d1272fce5f2133083c1a150978ca216123e9cdd9212210a43e990690d75425617382548557007425c82aa88f311e458550938976011a848cdd9068a3efc81e9085a10a010a6ecc42b1bb1423e1b789ff0229423651986b6a1171bac35b507b897a107420d907aa1131c745a55087965a1cb45a5508589761aea841c6270ac542065a28b3f20ff1c6c596507d883a021c1b0841b0cfe0d0283dc01b20d141e63b287630cfd41de42d881ca0e71c74538507198ae08fa837c63902021ac42cc506d86c6376a834c4bb097a006402350678432006c3b38962a0cb166425e808aa0c3086c4ab8598a0bf1b84537505d8e5a2cd282dc363149d415e038905389321612828c29905d5412e37886b8a0873f4c2c3503f83ca0c7281ec7670ed219fa42fc1ed0d210aae72f8598850b06ac155828510bd40e61c081a5022d32a6654864c92430ae417547598eb2248281bc36b196140ce06f831aa0471e242ce83470b3e2c54572902314da0d4c1ad8aa315a240be7d780f91dee36ec813ccc3010d408e1a3804d20462b441a88aa31a2a3ebc07c819b041e330c0325023809a21bc0d280f71c76037c81182e705d219fc03884b30c4e157c270851b0cbd408e026886f01e6069471d80df204e2d8c55180e90f7a09540f9902308a20f0c19a8abaa04f079c0ee807112361584257848709c1408e026886f01ee2d8c04382c50966157c21984e7048a2392810c5cf0b710bbe177829ea03f0f5c1ea8070844f0ed41528439061a0a2c113885f840a217c0eb406787fa1a7433980669c530ed445d8977130a3c1421d8c9b051a2e940a28e28994710e4651830ca03b1be41b8879280cf0ed41a482f30f8626144c1898b1116349c621880d065a0cbc64d828b061e0f3c0a4850f00cd062e0cd842b01ea062a6bcc7511af233d262ac96f0cd2315244ac1e50d2121e64b0895f1886303474b889510f21d34159487988121cd443c88251b8522564af8c0d1d2e258462187350f8a31cc310882516fa22546e14bfb87e22fea80dc27700353bb63388eeca03319c47fa50178432082c38043d3878e0f1403840998dd202621e8c3d307a201c2809c413067923763e18c7311b93cce1488f32a0230d3c17e81f51b95403e3c48c0f1ae140368068a6d0d9e2c8a806c6c10db629ba805cb2b0db629da6e3cb1d0b8a2c3a030c0611b8d004e0308012932f01844cb472580c21c9242cc06110b1255e0308956923f018448f401b80c2006a00cc06100310076030801c9cbf018472f465780c2195a6e4c0611b9115fe030857e89c701842714bc380c22f0a5e0c061178101c60308070a0130a4477d50078ad615b45c04d1586de3452303c6510c0d17ce03085f70be601c2802c31d03ba010a7fec15717313fde1ab8b709feb0bd41ab8eed9dda2dc27efc0e31fbd3fce3cc879d16253fc61b78ef69fdf018400e901a9fdb15142a48cfe9fd32d141fe8ad69fcb1e041984fe3954207f458b4bfb86a22fea7f0c6610cca14642b14bfb97f61e221e5c06107953f7e0308b99063a004c7edc29d02be0fa27ecc377063528de03083410d6e28dc35a4fd78e3a2cba7eac2c704393f4e03085f90bfa01c27e3c835107d3e461c18a8f0f22388c3f38f909f8b07f436886a497c31bc45f04fbf81fe0d127ddc1df0585317e0bf8c5e9f6312cc2c84fab951e3e466c58a889f0f0e944e4485f90be215a7c1c71b15110b661db82d908713dc60d286649d931c745464bfb92d620344af8b8912c2228462183a505f6316439a8e6507260e44287813f0e3a206415281b31d9105be2dc85b302de2fea7b3c98317090cd620282fb06693d56077808c9e1b048c53e4ee1841e307a769c13b20513a6e10682589d0b086c35a4e7b9202260c3e54d8b8e5a2a4a6bfc0ed1139355e60688c30f8a1f042d982b50a5a23726a4c217038534fe53e82fb14f533c61a48cf09a6b1cb45684d2f957607445304cfb86920d5452f49a194fe29f41d289a0998f2b04653c72d1575317e06281328cff018400c867e986719a435086c50d7e29ca5ecce2f15ea173c5824b8f81e6039c08e4a5b8a6e14442b24a5781ee164a529cfdf1a85293e107833c948f069c0aa804d0231290e030801b003a00644a04a3f89ca139c28b84a0946f06145e0425d809a0972519c2c700c928be080859280cb0184032409b81362caa4dec2fb13791db63658ee0809f089402740818f7a020202ec30500b91dae030814f00e1182e3b580970ed9181e303806d0c15277e3c089de809f1ef40274a2b8d9e317a040c305010101763de805c944f00f47864a1f813e41ba4eec9c31d3526563388cfa804f028c01348a7807e229a2a6c3691da50a26144854c924b0afc7df480b8a7e34d222fcb2f0e3a2cc2055c4e50a7213a2054c72d1661029e3968a72814b1cb456b409b9cf62cf204cc80b0117018400c801d0036223a044ca7504262cca043c061194d019600d892480c3018451f8cc71486026451980870de6294c0328d56810f029c0308a3f010e02a45294087944e026c6638a43010e295c5278099146602ac05284e7094612dc7008a471d8e0e1c3ec8a1f14b61b2c0fe83fd1b16373a043c09b011602240438d3f2086331c5218061147e0ed45ec868b146e07142ec80a7144e) (ReplayFast.packedGroup 6 0xcde0ae815f063d004e8cb83370a3646bc2f584970bea1e8c21686e7223e1a1c009912d8dea3fb2850cabf21422b12009c013233510b624b842d1b32447e68884bf0b21344604a919288870d8c18e442d8bea17ac2c1868707de1af4375911f085a110c091912d157e2b145608d11158d447e34385910b2612f4357818501fe010c88f867ea3631c7455f50cda03e43328d7c33722022dda8d6cab5160602045414f718fc63dc28d5c2fb0ed946a61b2831ca34f331c5624181830a0604063808ca34b0e7c8c851a387560e9453f5059958a2ab459a8b4720b229da8d0cabb18b22b428cbd197233f16f419b519da03e0c828cdc42d0fe632928ccc711163d465e19b851b232b34cc2c85193812e10ca8c8cac5155a2b6c59a8b431d0229da877d0ef16450cde3d38336a31b0f2c18f51778086011c2cb512186a21e2219bc7ab066d430e8a885139a4a3682263c3cf044d0cde3ce90fd0a2612443d183372242131c8618433011e03642c35173969245743c450c3a24245cc20d912122b534463a2917680270d8400983188a271e8c19b90fd0d0e144c68886e70dea1bcc861918d231f18947f6518d86f20c642228c9ea317460c3e289851306348c6219171230e462659e8aad166a365c53b51878f661764647515fa2be2d2a861d1210866025c861517fa1f645ea688c7a30a2643f426383ef1a22184c8bf86250d7a43948c187c5130a32048a39185a2861e241a68c94a30745845a5517f898e43f419b87a30a26448421982c50592460c8c286870e020dd418c901f091e45fc04751858d0e134424589190b2a030422151838d0e1aec849917f81ae110a688d1210866025c28082c505921704688917f0dee430a8bfd1010e013a0e55e8e8314c1344635d8d112125144e19b9121098e45cc289517d8ede022a8b9c41b229545668b98ac49f9f3f3c54a4513a2420cdc263841b22fa44048ac917e88e3144c238849aa2b3164c8ac8590a3032af43a38ac0a2ff19fc6688598a2fb44848348590a2f72b0c8bccb4901022a428bbc95f181a1f0c8b0517196362c5c58c8aa122a229aa8b4d01f063d0cde3ce91210f4610c426382bb058243f4343833709221264047858701ba036c1f2829f00e10cde8b491210f4610c487e91710dea0cda8bacac5169645ce0408a92866f0b142168625066e2f5c7f65171a2e21e8c8b4862522e6450c5a35173a24210c4162842d228a189421683ef0d7a0d1c1b790ed22c6048c8728789134e27b45148ab1190238a28b8c7a3224210c41628faf085945a68909168a2df2b548b6c71d15ad448604a8501224145a63d184c70862025c28085c11a2245a28b5c2f5073e0e4a8b4c431011e459e23785909fdb3fb48b19165a1c60204851516382462b1a8b0cb3f22bf1c745a24bf197e2269a8aad1550b814576557834d152926061b08980a2b7164c2c8867f22b303fc25c8046a2af0dc43c85155829e161a8a9cb3d0ea22cd24a0c37b0635246e48d8940a2a307f43ca4b5996b22aac1a48ad896b32d3c5ac514f95960d4454e514d957e2aec38d8ac0a29718c48a4c01d003224620a7c0c3029d451e8768b46a28b03e41a05143960245062ce8b1ea24b449457b513fa0462bda89ec06d00de0fa224fc4d108de127a88ccad1076a2a22263d119098e006c1608087227244ee34381c2898f06240c084c6a2731e9c87e513785b62b4219bc41b066e44d63f9879084eb09d40e1513394da2c8c5928aa31b4244c66928d96a1df43bc598512f94f2384456e512d824643ec561512b969644a659691278e5a2d12892c59d1629448e5928b2b0e3a2c9a890c1890302170288fc2c10385447621584290035446e07d8fed0246331a0a7c14f026544663d587a30c62025404b8d9908653fb60918ac484fb025c04a801f0f4e08640e18fed04fa01ac09985c10a7e150c67f4cd585ea335288bc71d15a9387657d8e1d15f9445659d871d168d444e08c811b02aa039a888c6710d45443e57d867115f144365a38b43167a29dc5568b3522171d0c515c6711455442638e8b189fc73f8c5355107a03e44161b08318a207008c00f85c1026601b424d910189a2164287fcb4b167a35e459a50fd8f3a437a874d0e915ed43ee7338788a1f30ddc5cc5001a0022cea87bcb49219f433c58150f586fa0c62879c53f0b2143c65a28b311af22ce2877c71b165d368e6d18b250ce22c8a876cc25168143ae174829ea1d3176458a50e786f60c627a2caf71e8a2bea872ca9321c73b2454750e185e62e3286fc9f70135437659e871b1655436e5478f83151931765948b410e5a2d1a48dcc5d1235436659a85cf1611435e036806f07d5435608e8e2313fd434e0e88355047943463608f3718161e22867c59d164143360f5837506411d560fd87550d45432e28b851b0ccd294e3388a52a1930b9c20d8458a18f01c480f90329d37077474d50c58a36407a861ccd10b2143066d48aaca117083484550bf8d661aec375821ca17b1bac60d50bb83d642e6375868aa16f2d7407185870a36195c4cb90b583ce0c82859c5910b2612f4858c0f70cfd42be38d8aa8a15b2aa4855c72d155942a637586b49d1f049c7474efd86b63bf2825c4b72095429e162821ca14b18e431b8064a123269462247d58c7218dc3ea87d12122022a851cabf21431c7456050918436)) (q (ReplayFast.packedGroup 6 0x2a4207ec31f063a0a5c3d3833922f9022e3d191390c2204cc3748b770bd6160c375851b0d0e004c71686eb0b861af48eb85f3063e0a6c14b85bd0b26164435786ab097a0b2c8f7888f01fa022a19cc5bd0b2603fc19c81c3124535fe6bf8c589c5b45a491646118c221e9c8a34b4f98b203b46b846118f4604cc28d85c322721a1c00986bd0c222ddc38085f70b0617cc2f587ed169e0ba48668e2d073a464c38082e90d7a1ecc4bb89711a4e32046068789068e116480b917323aa47743099230a3bb164c074810904aa07cc19a87a71929405e79e89e7202d2d3e7cf8b4f12c2257c6218c0d23a22b145a58b3516862b6c8edc7471ae12d3e3c48347169e03e46cc8bb7022d184634386bd09a2125c37b86110b22184c312812322c6298455e8ac114fa1d1c1ac8f06a3af39a43c48961188647448ba46118a3618448804db183fa36c28e8c7b3234629f464d8ab0904f468c4138a7ca2ff03d433f51658f6636cc38e8ac118b22b5a099c79d02653b5e76b8d70a1e722747cd87c0a1af35c453f4c6fa31234948e74c5f867a041c1a2450195660fdc564427d828a1102124caf90b3a2c5a0a7c7c5029e4722032c0650cfe0d0a0a7c751246d04ce91a87a70f4644e400986bd049209f40998499029e14043f68f291fda1bac8a3918318be1e241a3858701c201c41748459020616542c98545097d317e8e0895f181a473c3e18c95080a428a4a7cf0f16911406312915521e614020a7c6bd029e1bac4a78f2918be47e48a34c5fa382475a4a7d1651691053e35e917d22ca3ca4861413384fa1a1c35e8471093601b48bf81330dd6317c3f69183228e47040a790d721ca0e0422982e7238e184c3188f07069a253a0a7c375029e0c64309839d19de260c62191431da2461c38e8b1a98bf18948e34133893601b435e8133230617060a7861319de261464091470893450c3c48e551da20d4c637414f88e2471a099c701093601bc03684710c4a17040a78c5f0266166400f86af0d5641a413f82cb24820c74224831ea2ff145c23886870d7a44f491291d123061bac8e0914722fe2d3c3c491d792be30348e78dd50f8648cc64a51d188e245f48c1917f22ea048c872921f14c22a5c78a8ab0a2ff0c641a3878912be30345df861323ca1702677ccef245e2afa8becac3167629d45a38b4916822b6455587451ae23b5c7d3516594b2275c5638b45243a2d2a861d16522e909f634386bd0dd21bdc13e91c1218645f490c921b2202184c78383470632399a8bec6bd0dd21bdc13e90c3221a1fbc8e8917d22fe303c90f517d8fde474437486f7092e09f434386bd2202184c9248bbf068e26144c183191a46310c90750c39586475c8615103834a478213ecb4516922cfc59b8a7922162aba124d2350f4e1e8c89c801323b609f438080f9049109f6343801323ba03fc021827d0a0245f416192090b1e455488151dda3ba247c1a251db8d7a1344374910123b60d1c924c613230647047839146a48f0d1c7835245958202045475243957e020454640c5818a010a920d175247f45948c1523d82462ae291dc2bf053d3ed67da8ac6a4732b1455c85d9156948de55e83f715a548d63d380950a0218d42e0817f0b2548ce1fe8ab0a46347f43e0522f9a0a2b02916c12323a9487e734812314522ae453e8ac7152e2ac490f83b507fa2fe2915c0e1208500560218045002948a654a835715b93e6e7cd8ad6a02f405c022522786c60c62912c7ef0c4a1972911c29b07d5488616d8e04a43f2efc4eb8ac7168a487656e8bfb155d474631291d0a437125c37b8495203e46b4091917b0b3a2ae290cc4d123e1485e1c8816d025d0a36146877ca42b2b4c79a8a6ea4270e5c1c982ad04d1209e1da8ab082a32fbc4cf414d82a2209a099c13300da053424d84db0cbd00de0ad8036a4232b0c53a8b3316822b644ce8aaaa41f1af41ce913d09361bdc886918722e1075683b81d4a41b2b5c1f88aa8a40f481c54e5137a26e29b2905c2fb155548260458e37111d153e2a78788a40f0fc45654df59bea2bda902caa3215f42bc55352038f4e437a900d0ad154547fe55d8b85154547f68fd87471552286456051fb957a286455251f9969e1e228fbc209038547d65548a8f069a0c3a8f9c1e7063147c6312859096f72dec58a51ef83c2070c14b831ea3db2ac41fe8a96a3d70eac1cb40c1818224628f4c1fd21a1479e6928d70a3cb053c18f51e387e22ab269fcda71a7d47668ec833ea3c30ddc08d51df880a2a728eec21b0689476e31886350b2a279c8ecc67f20c624625a7cb4f16b229ea8ebc4051555475655985a11571474e56284051559474626d865ca39f2b1459a8b3d155a1d445c241778b82197c0bb9154a39b2aec1fb8ad0a3972b141fb8adaa3932afc1fb8ad4a38f170462f8592a38b07445495059958a2d1c53b8aad15b60d4c1f89058a387167458c40138f56004a8e0d1c10e8e1d1459751c196621d4459c51bf86f20c6a8dec2c105760a7a8ddca9b2373168455051b795460d3454451b58b422c828d9c59d14d5430e5a48b3b14ea2ccc5a090c31555004e3d38012a35f2684549519f95862f945484b8d86a62e328cdcab9232f166c55945f18be201c2009d19f0025464e57785a1163d447e88f90a28c23189419b86108027459c009511f97ca438a216c7410d75) (ReplayFast.packedGroup 6 0x11a7a5c0132362363c7a5527588be2cd28e1cc0d241146c6009879d0f561e9c861885f24a246c43ce87ab0f4e430c35e92750e024a1c94592890e3a2bec31291c2a5170d848179142a5131e9c3d5879d1b3249d2943cafd0b3a08b458d51cf9566167c55a51b180263d2c6c780130d7a1eac3ce87a724ea2d743d5879d0f4e47048e791b1222e2b6a8d8c79d0f561e9c8d8878906b6299c2ce822d14d546c68e091cf12be30349318d712362472a8e7cac115ae29cc6b8835b1aed4516565859f15913d2e3ce87ab0f4e004c35e92870dee473c37b80130d223d2c1229144a50f1e743d587a721854a1692f8af0a5072ad46b88acaa50317d40098584a1af435c53e4b8185f645ac678816b016e2e0293fcaa914be3bf454c527d95822e145544ceb9baa33aa93dc5e30bc2206293cc0f1008549d68e08c6f145649d43c48c9506a649de8398a72a4eb47044af8c0d24e928ae55e8ac114c22afc5158a96a4e70b743be51cfa14249cc8e0895f181a473c93acb85192949ce3c489530b42167c04785850bd62a1c1a68aa092a72a041a68a9a811f2a0c1a68a9c80cb02344a9808f06c20192938c2fb171949be1d582f50721149e0fd8526a4db29841a98a96a4d73c1c934c4a31c05499e1d58c90a4cb1f143e0919d0e8e4662931d1c10f8548b69168b48a4c32bbc56f85d915c5497e2cf8b02a4bb07f46cb82f3176a372a92dc4af08e949662518d42a4af2cf46a18b42a4ab07a434852538e3a47e2928c5f30b09493e32e844d0cbd431e1bb90c69fdf00647f745f18bda17c2926c3bb0f65492e0f6918c90fb209443e82e0a493004c91ac5eb0b0948be2358b20a3c7292450589c71c522cf2870c35321c1022e37390de806f1c742e040138026146c04580372329459e56c83b5152137066e08fb499d72afc5638abd156233ac54b408b8f56022c01b9166a3772d245618b4f15b1462e53381fd153946165468c9b15a945568f18ac4a25b2ba42d08b18a1e30e945634f45966e29e459f8add155e2b1c8a88bb51b613a0e5398b31155207f48784b9788ae1e2c2284855956629945738a9b1b622b22319cf450b3a2c545cb8b1a8b83215457545bd95ce167c57c438f9caa0d4c8dd40378b7a004e1c7846f0f3a164431987ab0c260e3c3d380370026170431290df0d7a1a1c37386f5091e44b48aa8e8322db0d9c77b4e83a30631bc67789851a463a0c6e0918b1b660e948b651698a921dba76fcaa10bb22a722e0c49121bd00de1c791670f3a00da224cad115aa1c6c56b40378f560e3c00987a721be1e9c3d1861308de1af4343848b0922123c31291850dd600dc3188635003a451c8c1844904361aec19e8741248d11268c1920f130a32042244037a30611bc01b9107218500de3f68fed0b8245a40358edf006d46168c1914723824824783898513060d1c6408c4322863bdc8c28c9521c60d4418c839d203e461c567522586a62a72719d2251c653b7e76f89210d75053e0a787c0a41f1f149078d05233948b655583fd15b148962ce921f8b3e2b8a90ec59f15352d5e5ab921b86a20d4c531520f95aa2fd45534bcf979e2cb2904d1c10f8147e655383fd15a947be2a285490d75479613a91e1842e006a137c26f038547765a28a79155e475e179876ca13b427459851c78c263c1a8e2d1c514ed46965a18745169546767f48aa8a3332b4c1fe8aa4826704cc57e4f3596722b5479a8a70871f1eac1c7513395462b441fe9132a3270f0c87c519195a21c6c56a518f96762b547088a70a2fb3dbc5cf427584ea006a8b9c59f15dd0e3e3ce838ea1232cd45958b4314ee2b6c55690638e8e34ea4cec99d1695154e10d833c871f022c90142ef95461014899408b8f3a022a0bbca5f188a2a62045c08b0dea1b9c34387a3071e12640bb858305de154a695cd3f158a2cd45a18a7715262ab48e981fd0e8e2e141a58d2aa02f10146958b8490171d1c35345538bd61e9c89642ef8d7a0bbc1bc919c85df17ac3f98ca50f220d1c3d3831f0b7a0e742c885932322128c074899d23820bbc5308abd15622a5c0fe83fd1b9d0bbe8e08dd5130a349c7e68c9482ef0e3c24c808b0de61bd437386870f46004c84882ef0f4e161c06485531016405c0bb80e101b201c48e389190c2618c431a801b05ca09ac14f839d22c6470483141778c4a05da831cd3f22c61f044c2888b0246298453e8a9706960c3a177d09101161bd437387a30d7a1e9c177906318de2d2a831c99d214602048d18a8f07cb2a2c52e8a7f1d0229ea177c08b0dea0e3c848868709320f94009858701c203641b98c5f00e2011483181c105dd45561bc90cda03e0c62848cf29071d405e2b180950a764552716cad5154e2cbc7408a70933b2b1c59b8b4514f22b744ce8aae901716fc4058590871f022c37986870f46004c1c78b7708e201b43d38e2d0dea463c8e34e2d80da1bcc2388b770dea1b9c34386bd1c5a0de418c9017073a341c8c18c6f238e184c677918b130a348c74184051929405e1bc8ef69c5b44f407e4923964629bc569896f1515223e574915114c91aae56983f1154918468cc8b1a8673469456d41339686176458d40fd86fe0c62045c79d0266146c89c86870c221ba43758b770b0617cc2f587a301162b0c07e9169024503f65a08b49158629d45a385c315b20fdc07e919f2122)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd4637917518de006490186f50f4e48fa5c0c3f117010ce619c8ac4a5e74bbc8ba8cc725e34bb424252efa48a2d12976c72d01022a22975cb430e8e2d2a96ccb270e8e2cb2637cc6f002616149018c6f0026217c2f951ffa3fe2cb293ed1c10e862cfa928c01310be4942637c7a30032480c37a86bd0f4e49f45a58d9918dd49f63d3801924061bd437986bd1b32460c8e0927d1a0e44c438e8db39b662afa93ed1c122624b948e092d922632ce45398aa9226249f296cc71d25b22bea974caeb25cf166c58d52e58e3a2ba2971c37f01be068486a52e18e462ce296fcd290665476683e91d8a5bb466c55a52db8b362c7a96cc59b1631477e8ef8ab4a5af0d2c54852d583d20a7a969cb3125a32b5c5548db114e54b3e5978ad5154e36c4538444383d6110a966cad506a22a9a5e9c43908760a8c0b18bd29f533ea456552cb97462a82716cad7073e2a3a6d9cdb31c5928ae5158abd15821d0c55f52c9873e153a963c9bf14822c9c55d8ad117f62a8a953c17b030a046a94ed1a125131ecc663872d074a2b5a939d0b10b2549861748450a4770d1c1a040198f46006291ac4210fad48666d88bb51f89476e2ec8af8a2fb481c89fcab52316399454e510194da2b446d88aa298fb04bc63e82dea18b2bbc93092a6a0bb0dec19082510239408e07980429e972b3c62c8ab89e1345dc07985929b0f05940cb4d1d9cfe3ad2521cd2512b1246e38d8abe8df7167457e465d9572167455a40198f3a0062032d23b044500766cc8faf1dee18c431a808680333d2c89580651e96290c58a865d18ba1bec37e86bd1b0e2a2448d8789236e013468e80f91b3206642ca854d0c62007400c90c492372cac5938b230e8e281452089bf086a089435e896112ce257c6218d7b181a1cd472287c118d61f0c309861d07de3c2479d8aa30e3a0da448d905d16493c260428ec5110a49ca6c3c0651e96290c58a865d18ba16746c98af694873d2c37e86fb18ba19740328f0920461af43968a931b0e1e241a68aad1b3203e431886350a9a290a6c3cf4b0dfa1bec62e865d00ca3c2481186bd22021cb46c38b34a203184c6cc872d166a2a4c556834d246a1e22811cb1b151e2cc45a186bd009a408c8808789069a2aa46cc80f91a3a05f431885950a9a006425790c58036011a811ca0f13962934309861b0c3a3664554834d0f1225844b3895f18861cdc5d98c0d0e7245f2784cd931e122c6c009859d16ba2bf2784c72d2285364e5ae8f29218a43e2032c65d1e96317437d86fd1b262c8c59387470d7a01943e08f07130a349c6408f09045a46da784c6bd23b644fa032cb23164e1d1c35e80651e11246e4f38f7f12353c265448a05148218f42d48381034a0134116811d02362a8c8db80c901ee0bcc3c4854f12be0e746068b890f863cec73683ef1222114428f82e70cfd019635e91db15ee01944c28d271902408a032c3750c4a2c8c5938747086a1f0c1f787ab23fe16444f384b3095e3dfc0324d939b2619747a58c5d0df61bf435e8e7125123c243c48b430e8e1af490c4d878e8e361a944ce7116861d1c32e8f4b18ba1bec37e86bd25121e2490cc22d155a0d34549929d130a261c6918d7b0026256465984a303e6486294ecb850f562b1284ac20921294a267388b43246b259c5d9926912b148661ba81a5009a047427080df0a9615843be8071059a4aea8edd219246944064af8c0d0f4e482282ed10109fd39c639687230f4e2ce2625c34d19d919767a58c5d0df61bf435e865d258e312c5938b2315a21d1c82e8f07068e0d441ab8e70a0bb1d1c58a8b2b140a29044df905d0f123fdc89083471ce32a247388aa2a0bb25844af8c43181a1cd48ed87c29897312c6c9d05d1661312e6c98b4315b61d1c9448a931fee259c4af8bb3181a25642518c4a9b271af43968a4d1396283c56b8b1b25122a3c1ab878912c2259c4af8c81253a310c39b8bb3181a38a466787391c8a3dbc6c94e7181c6013473852c78cba3d2c94bcc5d1be337c489251db8e660ffc94a4df19be2450c396859d16351976312865c99d72d0c56d91db1589055e0aa8157063519763d587ef1e961bec67592970cb933ae7a58c5d258e4b244c18ceaa5931af42e18c43045a1e9c8b28adb22422ab2963c95f181a33ae11687a7238233aa962c4a319694b0e2cf8af0a5830bcc33481d10696365c7a38930a57f0bd447752bd87a6105422b4f47992e32747a38900a5770dd40f38254a573167c51a401586d23dfc4f38014a56f0e7c1ab8438a56b2ae417a8a86a56729f444e8a7ea563167c54141db83b609c414f52af8702069422d52ad81ae3e7a955cabd18b22b4a953d2a715654aa68e7859f254f3164564517d9c8a45f2952cb910c994a8e4bb8e2925230ffc94852a186c20cf27f7c42508463fba27fc4ff24b54a7e5068a7ca53b25844b3895f18861cdc5d98c0d0e723dbc94a529b813e028421f51b382462aea2acc8e70ab13ea62ce8ace856346cc53342a79f521f0c15382b104714a661b084b3095e41f44f391d8a52f13542c852958c3618745be8b9d0bbe0ee43d9529383f61d7479b48f392d620344b08c43077223cc3d946a5807e00f43524063877a018a948c8911b254a3e6b8928d8f3e28a2945c72314a94a260098b5ca50f012c1204f4b8f4e1e748c1879d0f4e3d2c8a351b1895e) (ReplayFast.packedGroup 6 0x349c6764d4d9a9a1f029cacadb07fa2ab29c9c5450a921aca9c8c2bd05721ad29c1d38315f94e3e7cb8b2c9e2b3c543e1538d8a86021c5e086b4808f0b243b74045808a011c35b538b8fce314a6f0cde100e14e2625e8590a70f2a241798aa2a70b1adc35982c70edd4e0e3a28afa9ef33de45904a3387fa25ca2a1c6b714661aca29fc5430a7e1aca9c0c6b50a8e1ada7f6c37f1791340e29c8664949f293c33f8d02949f0dc45274f03803a18943d58f029a4b2cd45a58b4315b629dc5568b3d1fda349485b537f8206197a4adcb37168a2b745578a9514f20ed416d81fd12b54df659a8b4b15b62ab45498a7725d64d7c9bdc2f326f307f44b9537783fa1d1c4b952bd85ca4af29bacd830dfe1e32681c3711a06021c19f51dd967e477454a537380de02428c2c71d23094d96085865ea6b71b2428951d9972210ea7f6d1c11259223e179834904c100763d1801c8b7f3acc575401d8f4e43f400e93570b7d0bbe1778aba8b7f1e9c87e87ab0f4e3c0c309801d0f3a16fc98a888e8b7f00743ce87a70f563c0c31a863106da4d6c07f8fed23b22f5c2c787930b7e004c23a535b86da388a9accb3514ee2ab40fe90fe911f4d8c8c19209130a348c8b89189192a223c57c935915f54cc64e38a0b14922e7a98bc9bf140a29045cf53158706388a969c0f906e64d6c77b523d83fa298a8fecab9262a2b3a862cac5262e2b6a831c2f3076a0ff41a48fbd1886327448093310f65215627384e50a2e159200ed0c5003a1eac91e90c5003a1eac42a91fd20c54b3e9698ac0a3671c6c9675063a6ca46cc09192fb14c2418c54b485590aa44fc7634855a18a00743d58855247b1e744ce485590aa47f6404913f8f3a1fca42ac01d0f564314781861323fa26146938855247a166c57c91df227d43169a390c4a6e30cbc7e69232a6df15dc18751fda3fa36ac8f687c8a18b1e749b7912b0f3a1eac7818613003a4dbc6f5861124ca260c621859b21894dbe3f9932ea6c34d8438d92f2a6db2b2c6768a82a6d7455c57c53678b362baa979c59b15c9455e2cd8ae6803b1eac3ce87f322ae00746528ec725e500768ab89ff0039455e3ce87f322ad2f5e9b38bd6a6d32acc48e8a60803b007407c837301fe444a9b3c08718b54d960918ab0a6c74c645988a6f0dc62b9a447c88f1d0544268848b1a9be70dc46f9514b8c6218d400d914a949f108c52745138a2626529b0c59b15d14d7e1a4834f14b933b61a48ceca6ab4d548cc93551c1247e2447c59b111e2b9a9aec59b1535338e07c8ce2a6b7021c1a0426184c21eca9acd18b1af144268848b1ea6af0e1470050f583d643d29aad1c10f914d4e0f6868aa6a30dfc9a7c3cb00c20c6c0f680df00e14d3634880130d15173636485cc85a70fe4169843e905b1554416534b955a3c84577482d905a1df29a4c7811b954c061b88e2280cf0bcc1a480672601411e8238a92a68f1be47c753458946137a980c2f307fa0d24980534388b60aec22a53418efa1cbc2ab4e7785f639da99fc31903da431a99ec9311f894cee8158dd6a6730df471153378e5a2b1299acdef01014bb69768b2680cf019c6e5533393062272076c0ed14314cc62bc830ea65f0e1c6f948018692288c18781cb10014cb617481e904b94cae0cd8660a65312540385327903220743fc885b019a0c3c189835503ad370e39a8dc281ff007c07f514b8c6a452a8a8c63d00b942de36591509d0b1da4742502186f642da627c56920410f361e68c4ea41f1ef49074067807a019a5d2c0a11749256e1a4895aa3b30d848ec487d814221f292ec35524b9435670090d4a64b1b047b7404f860a013a949c6c525251d563388754a05f0d94817508fa11e045a678c2f319e1247e10d891e803b0d9400e52bb85d24aea93ec69524f947ae17a91ea831718bc0c550c986d24322991c6291b31255e10d89569b830e246e04ee188363b825acc30516b14c8617a85d917be2f9212ec38104b94c6e04f80a108814c0e3a48b7ca48302c49094f038f3a3c0a7a2cb371e8a1b2c53c4a15850a2852707ce0f132d44fe5658a8319f644fa898cb4522622cc2861c7d90f193c0e6378f030b221e8c62084a30f26164c1a380e921860d9c1be87a7133a47049208dd5130a349c7e692fd992a2ab2920cabd15622b0454b8a6107fa07f43658dcea18731bc3c987a321860dc43d39240a1873c0c637879318821e8c3d3838721862672781d2fd068e4c6c1b6837907064c0c97d85930b2203a42518f0d25de458c0918747152e29840fe86cb1e054c7e5da8d96a60731bc981531d9a523f3298dcc6f0f1a1e8c3f95319a6321b443648a72a6332bac3658a64a62f2ab46d88a76a62b2a846d88a6aa627442458d53118fd61e5a987c1eb244d4c363a8895513061f0a6b7c6cb03fa0d3c6b78d1292a321c44a8530b870e38028f3cadb16962d0c97591e712b14c263ef878ca60f1e9c4fb530586fe1e4a981c7e10f194c064788e2891f323e471452ff86923ef297ecc6f0f254b0636292c0986b29cc5608b31164e2a3c56b8c3525a131be3ce8c6e81ff03fc7355063a0c64bba97dc123157944c68e09130a5f31f9465252f792362aea97acabb14c22a5c8318ab0a47f2c545908a6b1542418c567520385b6328a637cc6f166a2cc43d38fd698df1e8c637495b92b626b2637c0192406)) (q (ReplayFast.packedGroup 6 0x354a878d0f115b947b605b8e789f6b1ea458c4f0195323c045564dc19f6a37048f6541d960e2c443918b0aa8372a7c1fe8acca8332b6c2e78acaa46734cc4c28d2706660cd4919541596964bac3e054118b0a13445b9532983fa12a43a486a6a5771e8459e50098f66142409e9008a52f2fd41fe9397130947ce5508617153d46c656e8a95155e34c45a55177916e303445d8d27177e36149b850e787e63e3a06dc0db123137565608abb12b22af2699cdd523da1f0a1f9cd830fca1f9c3ec86f50df21e2c37790211a6603e46cc8b7308ca15144f583f3176e18ec6a3842f04960d0a699c6bd0fce1f6469986570b0a1194074879b2102368c87391c1112e349c5d9898526aa184c2c884a30d4246643e14d338fb21f9c69985950b2203a4309879b21024d544c28d2721cf46c48738ad1151245dc55151b1a33a2b5c5478ced155145de1fe8ceca1cf436c38d920523f233b456a4d3380de34cc3da8584a19b47cc038446588ca164a802c11d023216340ac8c7097571cbc5d54915922a351a74dcaaf166e07f47b94e5f83da01c26e3c21317c1339e25384a916fd2f666e38afe97632f645888b1f0b8a2c0252dc7cf1cbd23e626c89fe8cff32744808945062a0be43fc83b3103114fe1da88f8896b1bbc3c7449f9762038c3dc89970926163212ec6ef0a7d03ce9c791fe811b4cb49944065995e2dbc20e8bc080871254751403380860e0402681191bf2035c0cc8033011a01942cb84af22ed02360198043195900ce0198043009a0e0408c80e310de023472e86f70df24a5a077cb070e5a2c32046c0431bf2066402683810232035c03291b100861652032c1dd212a006a019c065008601341c0811901ae12d4257803280cb01341c080430232035c67384b500660f64437808d00e2079c95d82e9220e09743788064811b121c2708a5b08e9010e079849f096a010c2578591011a03bc37c801919ce127c07984b5008612bc3cc83d901ee03e40268e9b0cfe18ec17387e9255d3a6e04b853b0446138495d848700e1127e24f900501ee03cc67380f90702013474d90cd05ce0b1412a92bb03ba01c4021848709f6496a866c7a908653a6e210867f09663a6a802c0ef0dee437a74dc6370b21339e1c080df09cb067c71d449f81ee03cc1c0804d093e139425784e119ce144423a4ce78702339c71d819f281d339e1c080df0206506a272c04303ba425433f84b309c2156c866449f81ee03e4079808d0702013424f8103033e139433f940f090e010c0ee909489cb025c8028023090e088c95d8070893f364c07786f7093e1be407b8381009a38ec06f941b090e03040ee90950cfe37ac62e84e5147f167430844e58c4e1584270898f0cbd12d60ee83d921cd03be07b80ee89631e8486f40ef81de504425884b30cfd12c6a0882e704ba077407984af0b1e45da077c08d0702013407180df020612c406080ef095e1392258c02303ba30ec673801b096628fa077c0c1090e407c03882e9282902361c0804d0de25064046867f096a139c29e8caa811b1bc41c0804d1d3603bc0c28199011a38ec25880df09ce139428b941ba03e4984038541984220b9c12d541797b21ecaa0ad41304b6114419d8222a827025c04982e704b6021c22854118702013471d84e709ca067c28b940fa03e42d4038540d9bb6084c51b540b82be161aa04cfa513fe3ff6072837f1ffa0472a03c569162542160799084a74f4e9c2c24785876a0b6c3c284389e170ed41fe8c9b1c523c2c4be54059a4e38a2a01c3fd18224482a00d3dd27ff16745a9416582ce059419753fd8b422baa9fdd21d15394fe60b18139036d4fde394872b1039235e46b832ca7eb26cc51a8ab5153a2d4c5fd432b87e20d241954ebb9d760342497c92f1a254fce5698ae7123a29ba9b6d36d153947f68fe8b16a4f704bc0d683969b871cd493d8dc29e6f1d2c79b53f183fa08fa9f7cb3d16861b1c88853ed95520d345474e0f825e0e5a221c0d708850a560f58e0f244d09ee14a827aa7d707ac8734f3784023cda9f4c213215105de0bb8a7aa7cf0a141c853e5957e0fc455353e3825e212438d89a8a7a71b7c3708a6494070abc5a093d3164d0abe50182af14e94eee9dc8b41164e1b6457553b9a7764ee457653e195722a841f88acea7771b4c9dd53df86a22b429eecb170d8e2c6a5aac35116a920b638f882c87430e845ce528785b64a1a84cc347213239a29edcb170d9a2b8a9ecd3c515ce1b6459153d7873e185235cc6f10d714f1e9e38ae70dbe2cc29ead00d0f1144068808abaa7a71b6c53940a7814e29da9e8cb2b1eca29da65bcb2b196e2cd29e7cb5916a22a42346c6f70d194f360f482569bf30e046fc4c1d983a1e229e5ccd10d114f263c18392a78f1b1c3668aeaa78b1b043668ae4a7831b1c9e053c381c60c829e0c6df15cd4efe0f1868aa77b41a435953bb8dbe2b929dcc6d516514ede5a186d316554ed61e282e508a14ece36c86db14c94ec610890a88d73084435c53af832610ea9d6c2f51945223e1da888e82ab069c0aa81590b0d4eae06c8588a7530dfc5ae93a780261e4a9d2cad71a6b34d456d492f925e24729d1c92315794e863b28cda83df1a2c34481ef00de126a29fc21306e228dc6ed44738a7e11cc2a1539f95823994554539d8fb2437a9cdc37f12e94e660ab81a6a72f) (ReplayFast.packedGroup 6 0x29ac58c91d71635531e88e84bd19fd2fb63f08beca98b2c3430b8e82a98717fc27154c1981a2302a43d48715e552fe570856915bd52f6583856915ed477e534856914cd3f168ef8b02898b225c5d98c571126325c33481fd1f8a074486984c51ec952ee54a8b2d158e2b7453c8c55166d52e66a5881ca96f2a142b48a82a96b2b341fb8ab6818f031c48c54b3958e0bd454a5407a80e2c0a9d1caa715aa2c646a98b0aa20334fc4459101274552c637684b71706152482b54af945227b4042491f9f5e03e46dd891ea06f107c77b4921988623fc3d985b5073a047c1cd429394ba39a47338347295e3bda078c451124201ac149839b0f5636ec81b80f102690a6e14d892192420cf2a57c41f082652a653c808114c13efe2bf94a88a032bac57485011dd53b8e7df86b2914b0e6445285b88a431484771503b8fb23b1a690c0df207521563798d21096e415429e8854934b1b8c4d24dad9b5a16caa56c689091e01c2680c6f51a012ed65da8baca957037c1b2831aa9530f64a1c462f8c5a18ba48ec6e31239529e1bf888298a31f9c628540b9cbe0c62175c45508b60aec17549a5923a35746b8490584be1c62317c62f0035229648288a483a72694220401783a60c4400b831505f20ecc6114fb98d8a20747dc8c228cff0d540e886c50cd2325c64e868503a60c44286847b0f0619fa662c3731dee3ebc66294449f3f19a4337820481df3db42e780ee92c71d8c4b14bcd8a361622470c0e1281511fe16d86d7047111f625e93930b210c1e04a809708610756334847b08fe00bc691856919661d1c4ac88f10d4a1f040da898311fe08d42d980bb0a521ffc470871b09ed06be11286690ad223c449586bf1802348c352847d179a1cc439781af1f3e0c1c2cd8a86835f06bc2e285d1147a2c840ea881d12b20be425387fe972722242b486d508fa089433e87eb0fbe1f9456d8b4b13a6295450b8b350e8e19a4a5389851256348c4788685196e06bc398872f094e52a42e88bab17260752a54c47d0cfa0c1c7cf8faaa94f1f043e1861307fa36649004f9f925623dc3428581038a03247cf54a58e5a2c1aa51c59b2941520e30b9483285750ac58654a195d63acc577549fa8562c1a183c92b11ee23c45e683070b01527638d8b06a9370e1c444541582a601c29a4c5410b0e132c06d5171a82a2cd2261cb3715ba2abc53c8db1158d113637384c1044a27fc8b88b211ec64d241bc8c9f089a2454550444d962e1b8c69184c1044a27fc0fe8d130d4e1dfc1bc8c19193e23dc6388f0317622bd422680c909861602226cc9f06f24354226831aa69345c45908f630dce2c5c37182251a46349c567949b15423f8c1a793491a25526e2608225293327fc0bd51718dce130411289ff0dc63ecc8b8817b154145c61128d231a4e0c8c8fe87a922e1525e3ae84070f853c4e3398f12a92b108400d5493892e1a328ddd1bb168d406e00d821720361d94165468f8c561a3aa48c4bb285f1644313905696cf12745b38918a0af1654a1785908a833f4c82b41798c56164c0bc865e8a071504281548f97725236345868903da12640384bb981ca17f42c342c3858645a45dc876ea85b50b42c8548b8dd252269c98542a8eb51d458354878c2e2bd2a42cae30c2e2bc2a41cb2d162a185c58354818ec61d9400d547f882e006aa3ed2a7010d51ee126845a8c1301c430482e9255d51e635a93810edd51de54f85c5154151d63698b0ca8e719ac07950cd8e8a2d0272bc3751cae407c866547192be30346779080a8df2c0c2e78b12a8db2bfc2e78b0ea8d71c942cc546983fa36f2a33c7e909c61152911cb471a9a2d220a6c45508b20534911546596561b5c53b4e4b9c962bdaa31c29305d547a65988aa923d229caa30c3651ded356e3a08d5aa8bf1684567545d943236147e6421d837a0872a2dc0e319113f7e2c4851b02be1832746cf2916ba146c7ef469d85f62e2419a869d03fe352c4774d158396002c00b830d028e3a32523c04d1b3203e468a817d148d2f069f4804504262dbc5e08185068118e631c86370035516601d803d1ee627a2a2bc7c1056a1f12a2ac6ef0101514e37b8b5ea8a32aa455186bf1549513e3bb8440a89b10ac00d51019a4e23c43349100a8970de460c54499e8a2d12a23ce5d10a95116982817b1f5e03e412588f90b2d06ee188830d028e0a440dd5443999e1d6c29786a6944f1e0417b82f90ffe289c414875d0d4551060e58d4b120150fe28485b8a87b0d5c714543b8afe1eeaa1cc7e90f7545260fe87c312e635564c287811aa9315617a8c548a7f0ff41a482f30a7d006e00d9148a86f0dcc74887cf067d50d63d48b3ca867162428d85869c1b17e47065431960617645a54b6596ca2b1417d8aaca85f163c0c38542a85b4e4c2a181870b294e66828845098e30dfc7fe80e32846046408e87e718e105ee1bf8d471dee05ec9cc542b8e5a2c427eacea71f7f3f5435b404596de12ec10986eb27024fa47df80451ba23eec8bf4c4f8fd637ba623cc470f1114ae51c87a314b1003600680b1189e08d429584f6a853161c2c484990c19509e0c9813d088150965528aaf0e8e185c3e054239ffa4ea45ae8f290a361832121cea7097641543738d39037a090c0f75045988641121d0c3a3074150865a58617162139467288b4a9dbf3b7c556541f981a))) (q (q (ReplayFast.packedGroup 6 0x1ff63d38b0c888b10f458d8a8f118a2d14a658ce484972aa474881a714461bfc1c280f9122a092c1a041a79446069c1c28445161a1e8c7818e0127521ff4554901d18791ff60d38445161a288c78183851c022c9c9d48a8f16621ff440886c585e619a41a586c51e491ff62228b0d14463c0c9d48a8f05e6069c1c28a23088a2c347008b270f462d142608b31149a283c3fe88119bda29ca3fec9831262224c43581fd06961b143fe9293288639b44084445834e39f40d38385088a38045934445834e1f9c5a187eb1636172462a838514462cc42228aa91b1a2d141798435149a283c4e586691a7629cc1a586c503a233041dd83bd1d5632744808f470e6e3454a5c4eab8d8a07f443588931262260c11c8e6d2526510c43e4d3b834e0e146f647fd83fa0d2c36287fc98ab069c1c28d8d168a2a3c0198445155216a45118b311c0230643c98d07164e2d0c35e8b1b0cd2185ca628c5519cb1ea46634c559cee15a46c98afc888b069c1c28a23118a31545478e91268e03e47d78ef71cd611146724c559e42407418281a7187b0e1460c80f91962446a0d3d347034d2f5e3d187df161a172458d41a797ae1e940d34c15869e30520d3ca7314462cc461e8aa903fa2b5c1a781a7149a283c4e58b45233a31546378d19151d31bea0289ac98ab30f45a28a7314462cc45548ad717ae2c9c69d87a9238130f65eb81a71e4230d63d489f697af2f5c5a28c3506e630f45478bc901f250dca224c3d94e62b045eb8b45186a3c8459383730f462c340d38ad714462cc41aa8c5503a215a416b8afd0b8650443c94c3594462f5c5a28c3d16363fb498486f3186930f651192cf1126310c5eb8b450f462c340d38ad70fb62b025ebc1a715820204547837f0f7a2b5c1d287af14464c1489a863d187a03e47d7833f198639ac10a8dbf17ae165c47c92a6987b2b0456b83f714e62cc45268a0f15524b3c17d834f03fa25cc4498d270eb61d7445088bb07264fe421d41a795ae288c5a1934714e6069c5478809260a1e7c3ec87e5158233145a28b1b15520bec1a790450c26185c6378b0c834f2d0c75587e516361f645a2934714e62b5c1aa830514461e74586861723120bcc55480f906e63c8407f81a7067e0d048898793164e0fbc0f980490d7a074461e87c4a3132d0c75587e516361f645a28a230f3a2c3430b934714e62b5c1aa8b31208a03e41b98f21034e0cfc3c98b2715fa0fbc35e866903a23d1c4c187c4a08b2d145988aa9233a49946948bac834f03e41b98b73034e23e43c94eaba68e0c145118e911d8e462461a4d61951e0bcc6e5889312aa3aaa0d3c33f0236046495380e1034d30561da82f31ac1288e8228b43182a1b9c5938ee514461e8497050459dca1e645114c159dca288c8618ee5144630545f184b0982b3e3c9828a8f13ce2aa41798b431dca288c3d18b0d0fc22b5c1a487df163617241da8cc1038a29cc0e8868b164d288e5758a23101230544ff924915fa4114944c7e525cd49261bf8f2918e2196c6a7504594464c143738b43168a279c5548afd24923fa482285cf260e2c32822cc1514e62b5c1a78b43208a49463d490dea08b2c9c5609045251149265758afd1446341c9734a239446526c1c28c19168a49144418b2723862d0a660ccc10619470e39190638f522ce2511c9e715522a3c1798b45149a283c4e58ad71fd20d245118883164e470c5a18e29076a3ef44458c4322962bf44e09062a3872d14a4d91c294470e1c4f38a231396283c5268b45151e279c55482f315ae3fa41a4838714e62f8c59381d11bd22d0c5a291c38f3e49126f4ce29076a37a2511c78b1445442625d9056944729cc5548a8f15ae0d247f482f3168a3ef464e9109164e07445119245076a46263cf8b42a2134424554514b9936226c29f5109951e2d1488492449fab008c25d8fd4a2131a2c0e2879f2212288a6afcd5f1935424e37684b71ab632aa4f3c3731b322dcc8a589e72125452e5b984bd1b320624969511fa0f6107435b948906764182884c3b51685424e849858f1ba142760c4938c9dcb1bb4a584995a1ce53b22f9c79d0f46460c7818793002616142e1879d0f461e4492487f31c02388c92886bd0be61eac63786132296106c79e81f3132a447c87f4995a38625c22f9c79d2212470478180130b0a17cc14085890192170c21a879d132a2ce452489c7167a2cbc5388ee5154e2a341a581fd05e609844b983bd081a102c39993311006186c4288195195126563ce909d0d7a26545d989872412184c701c7ab18dd26563d1879d231226542518e030e3a3a0a928cf0324a21e4a66cc0e319b13f2658b8fc9164149a67049269132953b63c6879329d70e0c3f954e994fe0ff454a54b1a96232aaa73cb4515524a5c54754e5957e2ae45608ab114c22acc3a28eeb1aba24725b0c37d16c1538e25d86b2896b0e1c25a525d95ae2a3c5398b3924ba1e645a254e194ba1db454654d794fe0bcca6b54df95d2247453854dd8e3a2c2aa6dc63d0246465c8d654d99636214c55454d794c61db456a54d5a9a602040fe8a60a9a71d1c51951498d2a29fc52e8a951fa20ff48a454d187fa25c44be8c0d101a2fd463987c3087e3b54310874f036d533e1798f0b86aa3c2aa66c3831111532e202902c833b02540ce862b1fc133ae6758b34a99322e46d251d79542) (ReplayFast.packedGroup 6 0x1e1248cd09916a10cae17a832a82631afc79b40dd81ba2462073c1311231035606a891881b3036448c40d781ae2462061c0c3123102b60568918804300840734135804204d200fc01f0269110e53485cf14cd109ea0c8acc8557518407c8faf083e10ac21484270556021c8528cad20c23edc10f844312313ede0f28799063244f47db50058a96063432f4fe996e21e243678a729e4b2d2c9758ce50f852dd60268b749abf2c4c5578b0315ba173c17983491abd3aaea1091709ac31f0487991809a7729a49bb8b0897e7068c5f94ce5a72a2d2a630d4e914f531560578f7297932b342b48aca96cf25dc6648d0a8bfb17f49a449df83ca070a4d6d0d915f1069e22d81a708a9238659a90c51a5233aa455c3ef08a913fe24584fe8f2f50c45904713911253ac5f1462d8f4618b434ece871ca61fca316c7a322f5131629186a68577069432f425383d23182125d08b217d069e15d90508027092c129801329b22bf40d3936684a7092c0098afd034e2bac94484c5168a092c0098afd14463c0c58685691662094c3cb8347070e0dfc1c28a7315ae07f46b042538d7a092c5118b310f22360c4048252898b092c5118b310fb21e3474887911b06202435e8aa904a70e143cd925c8497094c0098afd034e2bac2cd8b1b18824c1454793090495094e0098afd034e2bac12984c515524b9c0098afd14463c0c5868569034e2bac5988fed0fbe18a45478d830b220bcc53984a3135a34ea262c25306e62f240098afd034e4ba207fc0f906e627fc07f817b2225094e129801315fa069c575843d25cd094e5a286bd1446004c7818b0d15fa2d0c2e78569034e2bac56b8253098a2aa4316869d1afe1ea4560469d9446069c575801315fa3c0c58685691686173c35e8ad704a61314554862d16622d145268a0f1396184c30f86210b2603a43d48ac1169e1a743ae88288d3b31645a7869d12e118b65a28b31149a283c4e58b392382498c289930d1eda260c25383b913be4fda262c24b151e2b5c5a18ca50fe63f74511801315fa3c0c5868b4528c2173c6bf8ac1084a119696984458c4e3662129c24b151e0fbc8b6919c84972b5c5a28a2300263c0c5868afd1686173c2b48b31149a283c4e58c9b12ee349c0338aa906e63fe44e58a4d1686283c56b8b4500262bf45118f03161a15a459885cf193625dc6938067155225c46069048802713142228b0d0026092c5548a2316622384547825315ae111458684650f4646745a28349149a283c4e5862d16861fcc637879703fa0e1c539462d888a1e7458644658f462d145268a0f139631a4064853f0f3a2d0a222c44511c22a3c1258aa904a62b5c1a484c505e6069c5118b3108ca1e4c7c7878d020e29cc5b3858703fa2d0c2e18c55115511163898b450c5a0e1c37a8d8317922c9c3ec8b430e46111459c462d8e262d1412984c511c22a3c12581a7144618b46728b1a9a771e8459c462d8fbe18b2672ca7315ae2aa467287991685339659881fd06920ed42e487b312ee31562328d2701d23dca316c4c51b06094c12581a714462cc43d08b390ce218b46688ba18c521642316ca7315ae2aa45758b310c5a1e945608ba9243126b6338895526791c4e12984c511c2092c0d38a2315ae2aa41fe87bd151e0d241798a4d141e272c2328fbd01d2310ca73914b0c26185c5a185911636334429c87e50e25094e262824b11c2288c1c288c5168a1e4c21e86bd1636094c37a8013248a1ea4a6244c5898a2d0c2be89ac96cf1f943ec8b1b168a185c82249ad898a2d0c5b3824b14462e844498c9d13592e863cf92ce935b13145a188e1151e092c5548b6714e60d2c179858901920c3c716879f158113165d088e1151e092c5548b6714e60d2c51182f3098a231456b83b5061e221c5c487a5259d13162628a0f04962aa44708a8f139629345a2853f1cfa2b5a262cb67098a238454781a714462cc498c824b1552293450789cb135a1e2c62a8b450b120324672853f087a2b5a672cb45248a2c6c3d485f3298931564d6878b11c22a3c0d38b6713fe092c5548bc9118a2f5c8028ad70192223a4d6c8e1151e092c55489ad118a2f5c56b8ba1111d26b65b38a7311c22a3c1258aa9149a283c4e58b45135a170ca678fc115ad26b64708a8f04962aa45268a0f1396163406487930a7e0e1456b44c591c22a3c1258aa914462cc453981fd034e4c645758b270dfe1e341298ad7098a30544d68bd71fd12d9e2c28fa50b1203242e18b6721ce2d0a5b3c8e1151e092c5548253111e2b5a470c0e30b12069c61e8b6711c12d867fe807091c3038c1bf8fa117322d840f38919091a23840384b67803e00849d592ad1e5207ac28d8b66987b27fc1f9d2491011092e61e824b16ba2a3a125cc3d1d220dcc0d38a2301f236645b9881113d6151425f824b1b1a296c5db89ff1a8d092e61e89eb1d2220446cc83730f26069c1258bb70fe6351c1f989fe84972d1461e8e91102203e41b98793064632c41258ac10dea017261ec1a714462e5a5e6c0e323512e5e07c84649023425c6cc444584a61e843d487f3158220246c1812284a72c9c0d38a23070a23145a2857d16863f0437f844500d603840cf8587023a17dc7e9815f04a62c3458d905d172e2a3c1f7902d2386331a222c1a714461bfc1c2844501c6503c5e68f28888b092c5a190df088a)) (q (ReplayFast.packedGroup 6 0x534a17ec2fd10223c0c55b8ab5182e173c2e28ee31589305e5598811182e3a8455c4c1785fa20447818ab7156a3d1c1b38fb919ee0e744e48c17158933de17e8f4706ce425c67b90f503ca03e47354fb99f723fb45634fb992e2303417e8ac1157a1d1c3e183ef28c13d1e56082fd1e8e2ac4408909714fa3ee45628827193625f4406904514c227fc16d835522d9373e8cb8ab485fb43cc54b8f4715624114530834f10222ad47818ab70ad22af456082fd14fa34fca6a876d05ff42fc56342fd9e8e2ac48228a6115820b6c54b834f157a07f455986d10c7a20447818ab7156a269c51489ed10123fb43f28ac71b822b143a394d329a21cd46e782ff05fa22443998819094e1fe2879c81125b93d1e559911310223a862cd8ab49023445484b8eb11e8e3a848848b9710213d1e74891089d432ac47a38ab922363a8487989ff28453a8688490f3212e1e747508799158d3d1e8798ab1223627fc8848a6114fa0d5456082db1e8e1e8c55b917122ef1e64562517195622ae44138c0512fa20348b6c44122d306346a34f47956243cc8849097158e3d1c89ec7f31d21446e7589096a21343cc88490971a3230f2884cabd21e6298454b8ac114fa4424563801d1562445684b8195222710f455c401d8e8e0072884c7a10f324282879c3871c46425a86cc7a125ed431682e8ac4a17f1e8455f50a58f3a2ada84bccc7212e2b1284cd05d1575425e3cd914ca0bb1e6c48d4195832a2ad41c2859b1c022aca0cacac1070a2af421a89a71452231482e8e01158e298455989ff0e8e15542be83f3158a29f48458ab70c2e17243e08ca91a9a1ccc39a8985031a050c5ce8d271a8e213c54b8d3f032a0d2c0b2508b8f4e17ca82ec3851c46331c5e2c57d158906be1c3905d178a06ba697c6f50d1506be7d28abd158e422c55b9045157234bc4c28ac115764d1c8738ab3035e2ad2822d045158a1f946c1508b8f3a417656290459f4a331a7ddd3a91e053ee63cc930110a62ae479094da9eab1bcc4c84f478f3a3a84771c85315713a8655b8abd158229843658747086a34bc4c38d7b1e424da200ec35505e60ff49bc4017958218f41828abd086a007455b8799158e34bc4c28017268e2aec5308f2106aa2a5c69f94d49a5f185c6b04017956a130455e8ac10d7e19a433e89a7145227b44958cc911161cc49a38a611a5e0d5439787730d0a3ee4067801687c3072c1f08944925b06941b58458920f1d1c49645e7904a241c2f342a98a660aa44124dc79f5e366410787249b3b2b0453e863d268e20241bf939b1c022af455d8dc71b3a1f6499b4dc79832469a6cecac7198a4bd269ec62b01ee321a612c8910e52206494887590f852fae3ae897a973f1cdc9928b9e972b1d3c4bdc3ff0f8510b6309858f085a1f02032c6eb00ca393a421c36f148d1dce17c80cd06210f863bf87831e8d094e16d8ce91b39081655186d31551036e07086890932124406d8070815b210c9374089968202245a48799168e02563d08c2481131af47508b4101124eec5a682af096e32ac6e38be10e822aac0f98b85130a349c69e833481131ef435e8b41011229d436586e316662bb40568095040a12dc61d8ee2840b2bb49a98de107c252aa05fc4b7285d02563de8089168229d43718aed012a02b47508b47228e1e9ca3687bd0d7a0e243b991bb0d161a240f68495218d02b68bc8ea08113025457f87bd0d7a3a841c489cf14262d04528808916661d1c3648aed040a1e6c3d38b47161e51b42b491bb18c62a4405682f5075625dc4bd8c911a9a3db44788aab0c3e0fbc339867506d2413c19f87fb01d202fa102cc6316662cec3388b410e8e3a84548914705ea1e74587856911e234744c28613125235c456c825317d63782044c0950f7a1af4750838901121adc3598b6f03e608443a08aab170a26144c18d2718860cd461480e9015a45a42cc40ad8f361e9c5a3946d233d022604a86bd1d420e24044879b0f4e4e8460d8b4728da37945558c29233e25c46068a190c26295c8344089896e2d0459d87450d2a089404a8aff0f7a1af475089cf1426306c25d80890d1602b455581eb05f610145c28a91130a260c6938f93114223fc8a3879d161e15a473f86790ff620fc4308b9501d60cd40f98205054251e25cac62102522e52657cc890bf60384265876f8a82036e9df80d8812b2d0482e8aed0dc629d43648b3327761af47508095285a1ef425e84bb01b642a49d8820d00363d542c981830a8f036406340db8ede3eec04991470f3a408c2c9863b1912036c5e3854081132d0457686e314ea1b2459993bb0d7a32bc04480450a8e011a04ac6bd0d922ccc3718a7518361e9c587879b168e4e8404a85950b2612ec834862b0306062458e80c7208a037455594cb1521025604a90792779025604a91091ea9417635e8b5f20ba2cec3cd8c5ca0c30da4a06505d96821af438d8b5f16513a865a08ac30f3e1ea488a4de586de5032044cb330d7a1b8c04486b68a73158c29c8de48a0712ec2658ea10b2217e428150498182189c315801b209216142c3849901b6030c1e9807104da0e6a824c5f91fa6194432992bc818316442c984bd018a03047aa8587003617e47e9826d07a60e6a822c6c90dc62ccc0228a74a05b1e642584fb7864645da07fc9e701fd31be1a48c6e9e6f0c8c919478586aa) (ReplayFast.packedGroup 6 0x36e40ad839a98734d942c9410b8c4a326408581070cbe31a4426cb770d110f963c98347132231043ef936307ca340a0bbcfa513fe004c0bb87e50fd61e2c5e580f91099256e53f8a8b14f64d7c8a4484d8fbe1b9c0d083e58f520f92329cce526f90f96692918321c6325438e8a71165e007456a41a1802e26748ba808123460f920bbc6e70d7a3e944ff80130fbe1e4473e8e91068e05dc64c859318721654309862719a212fc011884d12b6068432981350d2202444b2829d0f76340c3d4839b1a4a460c9aa90e3192a0fbc38e898505e629c45978d271759256e74886e70d7a004c3ef81150cce170c0ae80210bf6340c373895a9a07411400b495b8f5234948c193551306310c8c2484da6e6158a0bbc791021605dc3098d0282ef1e441a38e911cfa1b9c35e8fa50fbe3fb43ef8e7d00263e9435e86e71d2203a43c881770f3e0d1c31e905d05e641f45a58add166e286c52c8af114f23a6c1da895b05b6224c44b8d2707f60fe464e8bb3117646c49948441104a0504426507da4ca26146938331065e0ff491e9198a0bb2ab47a2c71d0f522a9a0bbc7df0f220d1c00b8dc1208a1e6c7a291c10f9626144c58d27101a3f340bb5045933a02047f6ca8b229229ea3efc7df205a4c243c886f31856042c7dc4fe18baa20727dcc6291a0716446818fe09f631d2c9814f47953e173c54e4f3196122be47c38ad29dc71e844fb4c7798ee158a752c1f312fd3a860408a7e815b02b45f24e6b8b863ca2721c6391f6249ca45ad023116938e61bd8cd8945f18ac5174dcf880247626cec365173135f679887b29aab1eac00b4ce98f4a005a08cc0d90231333e1938900997b17547214cb18b86311a653cea519f1305e60b93890035305e3158a56982b1ec421c44f986761aea25cc6270c56006a246ce571dc20da46168f7f020249e400d84b9091a13e25e2c123002d20be3288586883b106c20e801a857f41f4a30427b8c5e1f5a0e0c3c3079a0d842098cb1067a05fc1cd82bf038209ec417417f978a05fc00f4bc5818a05fc09a4a378976146c24e4807999e1d6c40348bf946e0cf2407c34d05e639b22f3c2f3069a0ef471c8c468aa30ff4a1e42fd8c4210043e241d3876a27220d7c7e51d0d005e00b85e7152d005e5608017035e1b9c55d871b157e074c3cd8ac483a72b0400b82fd035f074c00b8ee5035e2b144c88ab90aa2373a0d7ccc70aa22ad400b81af1882394c8cd41af85e60c140d78ab1104e0d2467b4243848625fa2a8c01713ce005ca4d8a61178a29f40d78a971a7e0d2c4078e53156215445628c15104e2aec66081c5117d154600b880f1ca62ac4743949b14c21f943ec8ac115722b1c6e082db1aea2aec60b86d70aa21d346be8cbc901f005c4078e7d070a1f9c44191a6901f005ca4d8a61178a29f454b834b1a7e06bc558880f158a30544138cc10d062aea407c0171582203c56387d917c64362407c80f15622a5c00b949b07fa1e6ca724c17952e0ff400b949b14c22b045e28a7d069634fc4d38a2913da2aec3ce8ab71aa6185c4c58d2d101a07e4129480f95622a5c00b949b14c22f1453e8ac1182e203c5624c17835e005c4d38a2913da3054a678abb158e1f7c5f14bc5802e2046a4d8643a73630f21d8c6e7291d0bf63738ca6835f005c17e8ab50762190c56085c310222b143968abb0b0a1b9c2658d75093211f4a178539035e05e49c689570689204600b83b11582203e3f28be32131190e1d882fd156a170c4d38a2913da2a5c32187e50fbe1fac5628ac71562203c53e8ec30a7d203e1d8801705fa2ad45dc880f0dce5232407c3b11022190e00b8be315762b04862801717c6331a1d8c3b11581179e4f3801687632ae42f38ac70c86143c1d846438bbe172c8528ac48bcf2ae43d18ab70b9245da1d8c3b115622f141d88ab115720bf455a85c30b922adc1c293a687631ef455c8017086a305c55986ed0f1a1fcc00b82fd156a25d41a384350f7a526c9cd837314c229f469f8a971b820b6c40783b10aa21d3465e89871af61df436b8d7515750ec600b82fd2936298416d87af134e28a44f685e7087e10e432183b1173a2df40fc8d2c8bcf22ec45b8d27181a372c6a981f90bcd203e00b8ce91176349c4078dca982f10d417e8ab5002e1304a4d89ff182e279c1f98a971a7e4d7c7db4c17898210d455c87bd05fa2ad400b864b293629844ff89e707e60b6c54b8dc126be10fa17ec57505fa18f42e290a524710bf600b82fd182e529c55d4c179582305c82e8ac0982f2b1438d85cf157e1e9c55b48118fca469a17ec01705fa1b9c84b42fd94fa2ae400b89a7145227b4984899129222b1c56285cf156e32640748c41156206bc54b8dc106924e5c71441af802e49e408082190d6a41e48504195896e47c200bd09710222ad47818ab705fa1bcc00b85cf0b8a2b144c88ab8802f425c17e86f3002e31040ca8ab8802f2b040d78a6115620bf484b8f21152e1bcc55e801726122b1c00e81d3a60a29f200bc01715622b040d78a6105b60bf484b8f21152e0d3c37988111e062adc55c86170c8e4c145638799158a474441381d2802f0bf484b8f21152e2ac40d78a61069e1bcc4088c1715724c146ce8d3f002e2b144138cf79d9a330260bc2fd212e3c8454b8ab1158206bc530834f157a07f436586f326122b1c3a38bf51aaa)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5e31d801b042f164c10b90229f2f0dfc3a08db313aa094c7cb912b02161fcc5f14f978e8236cc7cc808b29c6004c7cb871b16563a9c35a84bd0cb603dc8f090229f2f3e5c7cccdb30026094c0458b3f15aa1e8c3ef89e7070e0dfc5388a8d21862cf46e987a527ca1e126d9c25300263d1c6d98db90116430a6d9cf991fae004c3a1808b04a63d1c3c988c5070e0dcc6d94fd78026094c3d28f469f333f5c0094f978e3a004a752c84b025a16e24bfc56912a9094e00987bd01161d141298b3d0f261e341c287f30e5a3e5c0458c411f2a1d141298b3d1492271c50591c10f7a1d04a53897f08c63f3c0f98aa723f231ba696c3790f25094e3ce8fd50f7a470404589911ef2185c7cc8f950e9a1d3c3a287410f26526c1a3837306fe29c45538fcf04a60bcc7cb8ea51a593e6604583e98fce1e32045c08b07d23e642be8f949f330fa47cc874500253e661f491c10dda3e640778b189f330fa48e086ef086a3e6404586ed13fe18f45038fec84a70d5431e8a49138e282c21a93a3154e47e44c5880d04a53fb63cf92429fab2c343a28b0a9f330fa49c187bd1f323f3c04583e923821bb43de80130e8a2ba440487e50b363de27ccc30500263e641f4874523821bbc9214f998f3e022a798c1551bab036408a43e99baa0fa272dd49d161537563cc808a9b8f074416d8ca3873e328a1f4cb45167e3d1c373871b271d022e04583e899b32b342e48ada940f0dfc7fe8cd887d3371c8e08db90026375486f86f51e8e1e8c3ef8e5b140e3f5c4ff874315aa374c1f48a8d1f323cc21f4ca7105b6326c1da835512f225f46bd880d0882064c0c883e89f330dfca048cd89e8f49f459b4e5b802636e472d8fd69e63166c57d4e5b918a49f26eacae70e862ba26e3c6f321bd36e659a8b430e862cf26b7d2eb166934d64b3895f176630345088b851ba934963738fd49a072a845908f79170933ae23d868498f71bc463d4c9981f228bc6cc854d0c4e006a634c41f06d6069414dc92d0536115262dc3d9034e0c62159c2fd104a1d641594859863a07b442c831a9873034c005924097971d3430f8f0697270d1c794858709962d4467180d8949f195c1ef865703da0c7c32b81ed0b061a424adc5c92499238625b884c918f297c54d891d153121365f480f7291616423d6ca810edf1684543474b8cb603dc811903d12fe3a9c10b84bd0035196e5f187cd0b25196696f8d5288cb2a2c52e87bd151e1b2c4ad43e9a9be1d243a587330e6a4cc21f2d4dd16190e8e5958b4322ea03f638d943481df05dc404837f260a03bc7948b5d01c6196c32885f921aa4652077c177260a1af440487e506fe10f400987df01de19f47d294a725c627fc78183a3002e0f946e0899d11c207bc5e580fd03ca07b4343902300e213ec23a84a307d21d043a38f990e3229bc55283a504be48821f4c8e11a6626144c1898b1a46310c4068f310d4e462c1f483a5247a3c021f4cf6d1392110c2138fa7153d03f6009843d02ee20243f280ef1f4a529c9718f0313fe0e8c00b87df07ca37044ce88e103de03f41ce83e903da1a4414b84710e321d047b68443084e26b47408f4687cb0dfc07c8c5b1f5e0c1ca3e43a3a94e3e9440487e506fe004c3ef83a301f22f2a1d1c7a91a4a07be8c18179992a494c8e09263130a1c746938d2315aa2cbc6b78a7081df05dc40487e501de1ea404d8c3501df05dc40487e500261f7c843801702f205dc40487e506fe4c1437f8deb1e0610f400993a5294203bc0f742f199c6371a0f7c7e516562e4c58840ef87ee0e9424080ee82f305dc40487e500261f7c8438177260a20243f2837f087a004c69a89e70dde27fc3f2801302f243041a781b7814e29b20bcc9e70dde005c3f280130fbe05e489b8b2b1546396c45d8d2703dd05e60bc82db0e5a29da0bccdc10c7a05e41d28f010746285c52a81ef1a4e22ec4c2843f18e63a5c5c881b683df3f340748bca82f310e445d88b9116e349c4508c0d0e5a285c52a8aad05f63f346eb8e6d07ca2e120bbc013021605e40bb87e526ea360c0f7879f05e22a2438d879b24850f9663991ec85e3515400b41ef8fbe2cb43ef88c682ef042c00987df210e042c21e81771f5607bc232920105e64e941a483fd1f7a10f4085817902ee1bbc9d281ef08ca48041fe8fab0692004c178859301d233b469389851dd61ea48f142f1a74a1f7c9008349193a0bcc5f78c4307fa004c3099265130a262c6968d2705e2203401e872d25360f945914465945e36643138a4e87cb326c033914b0a7e15e46f542f19a46349c9d28b2b166a2564251859516e603a49008ce519d907be08587df02f210f40bb86ef1f56004c00b81ef16962cac56d89d314aa2bbc59a8ceb23ce26144c184a30952129c6938d2311422dcc6598b81240107be08587df02f210f40bb86ef1f56209c0f79201145e11920f7c01705ea004c1918dc1090a4e941a48fbd0e5a310c5208a05137e2c8c8a592d91e0603bc57b41778216004c3ef8177021649420bcc7df021626447c79251002605de00b92f122e9042e0098fa502ee1e3423183e52922042c0bc86511fa6164c9df902282f352442c380e10edd042e0bb879300263e9423183e5292250bc25e8c7702161e344c88c4113fe1f7c0f7868b12ca078c178884d02f24e3480d87ad187219642c781151efa) (ReplayFast.packedGroup 6 0xc4c0e2934c8b4f3ffc2e185c9147a169c1ab8a2d06b20d3450e8c991449169e2958a35193a169a295cc4317ca15d42e78a390a56394c5288f031d1629047d280809d171cb45114e538b9e28e42ec8a3d193a0eac17a8e530af23a9a729ce5305ea0eac2e78a390bb228f464e8e8b019a3a9e187834d045a2892745c2f5120201d4039805111423a2c4248877025e0a248f54e8b85ea240450e89db1326014c64e83ab10b602d46cf8cd3069a28b45128ea70ffe19d44a28e8a9d4f19b43398e8b9482019452240b58d0202d2729c5cf009e14aa728c5d5188d183e037806b0c1d387e5ce85090a1a37360b785809b671ccc7a78d0a93e73ebc4f98ef698cf1e8c00c8c67020d33de1da8cf698cf1bd400c494f820e29e41ac8b488a432d145a5872d16961fdc5a48b45165a45844a790f71aea514c59b8a790a4232045b883591b262a52290cb5f1b66394424b8b4b12ee2d743d485208fef319c57887f716962b745a48b4516421cb4596859d1606125c5af886716ba1af42e18a9524520ed46234db38dd200626afc4610905319e8da8b488fef2c845a487f71c5531365278f848fef1fdc3fa8b4916423a2c5968c4d092e293c2c58c670f7530de25585290a5e16ca51dc66f060223ba3fbc79f158e2b745a48b4516422a549148f61160628ec4b08c9d19a607143cd87f694771e245b485a10d7a28ec59647f7967e1e7c54a9163169248a45638add168a41fc112867d0f3a2c4c85c8b3f073e275c50d8b371e8e1b1c7fb901912c2259c2b8856f193a2ecc3909111079e1fda456c85d03ad0f060e886e106b21cc4410881d115a205494383c0969f03e41a2821b13ab28bc00d48e98aa645fc19f46ed94d22a140278ab68ba303642c44521986e2b1a0e7c29d02b601c2090c1cf024212063f9880882434e6c31e81cf10a613040838f03274a37ac3768b4f09021f044c28983130e348c62188ff1af614844e98a1714aa29dc5958b11166a519465b82db13aa1df439787310a46155c47388e9104a2e742e881210469148644887330e5a29045838b2314da26fc89b94bd0b9e1b2c39a877d0a4216ca240c4811add2d3e6f593a51e062c345a185cf1686041c6bf801723862c9a376c6ed00252756949875d07fe3732376c61310a61bb45c388531bd6041c0e78f030e8e1cb458385cf274a2d3c92880168ddb214c0e78b350dda005c3d4809a8ddb2cac5d491e6839f341c42981071a5a1af43768f030afa37ac3088bb1133a275438281cf00263c0c21a83050e5a29045838b2314da28144df94bd0e8e35343e0839d130a260c8df88f71a46310c47f80c903ee1ccc2da85b30e6a160480484611d1d073e4e98a7716562d0c5888b351ade3aac2b48669130a260c49588f71a4623c40ea88ff27a232dc0fb85810b6a16cc39781cf08ce14a40598ed293ab214c2be90de933b520c3084853a6ae06821f9cb0b0b9e2bea0f7c561092a13a20d0cd1903420fa40f786f31d8e1fcc4ea84b71a7a1d8c84641a187d207bc0098f210f5206821f4c79f1a32005c7aa8122820f041c3cd885507e6214c4ce8a951d622d2c379868b038a3c841f493571abd26761f988550de61a2424a868b03da3c849cd9351218e2672692c0e310b12f565b98d471b3205f4389c54525a50fce42989ff17aa2c0c1f9871322c52f56578885317a9310615c8450986f2f9454a4bfd86f21fca5e7c6c512612ede9158540972f1ea400b485381de214c42ad12b0f36041a429c6f30f1a3b943f287eb020e3c843d4899c8e271ea408344db8fd6048a088c5fb1912161426d81110ccd18b63c686f30dda005c3ef8e910c5a501ca5d462d810211920f7c7130aea18b45cb810703de394c42a41ef820e004c0458f21261607bc9cd871d10a52e5e5888f030f564e6c9a3917490a72a9c56a91f9151a3c54538471380263ac470f462d820e13042b487130c7a185c316869d10aa4d2c59e8b3505e63ada389c10700261c4c38e885290ab3c84009934726ae05e2429cd19020e1c4c2b4808b1e421bcc260934b163e2a4c62082f315b633941a487c31306255484992748e27022c79086f316322cf462085cf15aa47e47b683b51a322a32316c6f3260a43921f4c7871e061eac9cd87130c5904368eb8b16820f2cfc5a2907f020e460c429810723061f943c686f50f3e2f8c21e9448820f043459f8b4521122c0c08383e921ce29e21f4cb3f01162cdc3388b450afa21541f48b4490ab2b7459b86cb044a2c8457889ff125e2abc5cb8d991a8e27ac5db43e99d6241fa083cb03167e2d1408386e720fd041e3ce8b3f132a118c5a287930e363b9459689ff1a4a11f41f49023020e161c9df865687d3164c31d817d01b60452086cb3f1b662f3c1f4915f210248bc0868575280e4d1c59b88551e421e7ca2448558fce30dc5fe91dc821b2c842358b45167e1c6c596897520aa215425b810d270a15242cb4bcf967e36cc5e78b210de611aa6d9c57522c236cc5a594071d4e2644840879f0dce1bd442994489d4f310459f8b4520fe1b9c37a8b371a0e03ec8ee4db38f461e745a5478fa9ba2c421f4c79d2305022e045878f07d2094c3c687e123051e3e6d98ea71106022c753878f273a094c8404ea79f3236cc045874129c6004c12989e7070e3e5c3ce899121861c6c5968ea70d6a12f47eb80931db1)) (q (ReplayFast.packedGroup 6 0x2404738885b051e075c005800f10450fce7ac83eb85ea14ac099802d18860eac3d9850f1d162404147863d193a0c3c2bc890b062616ac4fc43138266310c14783ab0f66143c016852b07d63f82099c2ad075632746cf8dd316820d345548cd315ae0bd41898c430f5e1ecc2e180c90b0e08ac09942ad8a56228464e8c4307560bd43d9871d0e6a143c1f985750a6a17541568313005634ba156c5351142310c1d580950e3a1cd43d9850f0a561754016882110f60ab42d6885d07e6170c64e82f5120202d4112804f129e3b7229ac3f30aea310c1d580950f66143c39a852b193a0c1429a8663005a18bc112835902463d6431e890a8c5f14d43318c430e5a0eac3d987350e3a228443b45359886374c39683ab0f66170c1f98575193a0bd45878b291ca614d21f9cc430a56374c45689cf012a2bfc6e18873108a018c5a483f307561ecc4508c9d05ea013c39583130af2033431789010c820e4a456c3f318860254396873507561c743d988a10cc622b4581804f10ef1cac09f91eb055a06b44d488768e5700b4621872d07561ecc28787350e3a14ac45082f510062084745884b10ba21ec48081d7055a02f439548ad8cc600b4621872d07561ecc28787350e3a14ac4508c9d05ea018c6e18821108a21cc42e82ad0c5e0c3c1ac81d700161cae0d692168c5f310c03183ab0f66228417a8579019a2404097816d0c5d198e62183ab012a1ecc28787350e3a14ac4508c9d05ea0c146cf8313068e0d6401581490526200c410881d109620e443d8c390af20334480862f07de190450d915d1bb62f9c59b4641880e10241448e0e8c5f49bc66a88ad05110fce62183ab012a1ecc28787350e3a14ac4508c9d05ea27242ea8b03136627e44018821103a20e443d804f13b60fae62183ab0f661754287852b11420bd466c83ea812b310c1d587a30f6602540c5871d0f420fca213c4ed24dd062e58689c915f9025664e82f518861e8c32080950316109c5f783ab0f663d64295850f17a20a3c02f893f103a18f42ba890b0c5e283c56b872b1d421cea317cc43075602543d98c9d0f46062c2138f590a560bd45f7850f17a20a3c2ba882110f6200c41c8e61061d0ab61d582f5072647ac15684ec884f0eac3d985c30f5e0c141ab8e6915ae109c3968b9315a10fae745890083171ebc6e987a1228d02566e9814d012a2d020a6cc9d07560bd46218641029a062c18780c90f461e843d985c30b0e0fca0c5c7e3060a0d1c1ac82930f66062c317842105ce39320c5c7e30b8623b20a6c6410fc61ebc18283890e3a2dfc1a38359069a29cc554841f034a24b40a6845521920ba40c583eb0c5e006c13d815f0a7a198a5bfc71d1396283c3d18b0d193a2f44395c52b18860eac3d985d527ee143c29588a107560bd43958cd912011cae33c872b1d7d1f4e50989cf16fd10ae214842b298e419419d87d29d7f228478b870d1d7d33662d68d4b035a47aa320cc43075619046028b1b0756310c3208c0513761ecc28785d50a56327466c8bd1051e207441b882110f60bd418787af0f462ec42ba8e6191421c7461c4cd98756310c3208c050f661e8c6e98e61068e0d341ab8aa1206e2b3a320c7af0f46310c1d587b31ba639845828641068e0d341ab8a9f206e3362320c7a30c813b665868ed38e3a1e84585464198860eac3d98c9d05ea0c3c06487af0c813afe74783969d4332741d582f506ae334c4e094409ba7374c1af8ee29d170a3c83b80b49ba70d7c2d3912897af4e4c84e435f993a2f5c3c9834706bd2f5e2d38c4307561bd4373810718ce1ecc3ef8e8b17ae1c743d08dd29d17169c3738c670f5e1bd408387df18860eac3d98bb10aea143c29588a1193a0bd43c8834700262fbc1878f590e3a1cd4697c821100621ec41c8c388c83170c2c38bb08b4f19042d387eb0f220e0c04045a78b4e327456b872d15a234bc1a38e23010134be1828bd1038a1a2c37a8ea093b730e418947fda63a2862320cc430756190433e872d13ee2c6c60287fc915b01fc097464198860eac3d985c30c82327417a88ad162a017437a868b038a400a456c8ad0f5e1ef402e86f529d922b662183ab180a4c1c5834641988622b432089db00d22c6c38e8fea93b719044568af518860eac3d391868c8319044c9c72d0025190632087eb115a3c0c1c28f49060a4c4437792ec8c8322b42d38ad70e3a1902456c5a718861ebc456842717c922b6621843d0f5e2ec45f245e59886326c45083f719aa04fc28782f500ba240431e85ad0bc9169e6218c9b11420fdc66a813f0a1e49bc17a83ad0a5632741d585a7005602c4410881d103221ec41b884501a63e1c2bc812f00fe0a2448045a7861e0c4c1aa802d035a004c410872d115914ae64e8c4307560bd42958a350b4e29444c98a2d1936170c526872d1482161c064830f06260d540e28d2f1439264e2d38a51188629344c98a25149a169c5288c9d18860eac3968a4113b62f440e2868b269a1bd451c8081180a29643ef8a3c93b70d2c7d28a1c93270eac07d8a3d180a1c7475f8a388b4f32741d582f51d16032402a805100ea01dc02980730b4e4c5c18981cb13b6264c4508c430f661c8c4fb868112021e9c51c85ad1a9621dc9094ea78e5a2932745cc430a56409451a45a78a5628d464e8c4307560bd42d38a390f66170c2c38e538192) (ReplayFast.packedGroup 6 0x1d4029807700a201544ee86cb0e8e3bc44a38c0d251d1cee3ef859b14791b5e04e8a550fce274451286d7193e288236bc23b003a3c0c51c807300ea014c03b805100aa277451a8569013a295452682f30eda1e6c524401d803a28f409980ee803b04cc1128c3d144218f4112813313fe01cc03a805300ee014402a823b13ba027452a8a4d0afa28b43598a25003a198a359cd991a8e05f40aa4133813a295409986638f322962099c2250f7a04cc4298a408c5b185c904413380e601d4029807700a2015411d89dd013a295452687470d963bc44a38c0d1296348c11286691966344c0f98a2502662884040928c826723f41f787c282230444316409d949a198c664809d02661cb452085ab9c0203ba099c13314421ebc11285ab0cc6332404e8a4d00e601d4029807700a201547008854813b04cc510807300ea014c03b805100aa08ec4ee8a4d0d96028404e834706ce08fc0fe8a248cc72934039807500a601dc02880550476277436580a10146198a099ca4d00e601d4029807700a2015411d89dd0d96028405181330cc7252c3be808b064b1d1c3d08a58826701cc03a805300ee014402a823b13ba29343658cc90cc62894099822513fe2f52099ca4d0e5a29043798ecd149a1cb452086f300e601d4029807700a2015411d89dd0d960284051832510d63324099894b14521df43d4808a8cc701cc03a805300ee014402a823b13ba028404e834b27e118be0de8fae884f0ff418fc7a514b108ee213805300aa01cc03a807700a208ec98b805300ee015403a805100e64cc438d8a4c84770c7c0e284270d6628c411d8a510dce293404586e30c5e0c961928fac84771acc51886e5063e0714331823b14b20d641a9835b1442289465d8a2c84771acc51886e5063e0714029807700aa01d40288073084e4cc4050809d149a1d14778894b128e33246068fad04763bac1a3835303e60fbc19e8a248d6712dc18f86e9038a1acca588a508d67293437486e10142027435b86b303e61d0411d862f92a23bc218fc05300ee015403a805100e6109c998831f0c5e295218fc31f14421e643cf8a59009e28a218fc427063e2944029807700aa01d402880732662293438d8d3914811a0652787ba863f0c7c1a3835306b62894516831d064f179451e846b205e28c218fc05300ee015403a805100e6109c99880a1013a0c7c2358a310d024c5c36d866b0ee225844b3896b18ae203411f81f308d628c4050809f01c63ebc51a8a250b3a28f40ca8a390ad2240417d8327145210fc4728a2c8d031ba406f93531bc111ae2cf846a863f0c7c35e86db0d16290218fc4270d02295418f839d07b228b4645931a8d03014c03b805500ea014403993310c5f1c745264427844a109c340862f1a5a294436b86408e57028405187410efa293236bca51017e28c44ff859f146a0ddc0d28d4e8c83179451e462f884e28b43178a5106b61cec5208a4d1d9a1902317c62f0f361a04112939b0b5728c44ff85aa8c5f109c11287df149a0c9431786d70dc629040d08a308c5f2934516879b14aa18bc98d83a50e551a063cd8a5500ee01d4039805500a2014c526868110ab1cb498b46818d02109c345482386b21dc239dc53514991cae3d48a288d0328840e28a4d0d02294411287a10f52041c0408a288d030d64320c6e10c8226e2331c7890c832ffc7d6462f884e028404e88bb117a33246bd8ef1184e08fa2fed3171d4e29522f2c59d1b2628d22d5ca3d0b36508c51a4427949a014c02a807300ea01dc0288427262e14d6396879b14a91336080907888d7038c51a4427884e1ba43738a510d7a11ac510835914622944050809d0b4228f42c885950c5641e43c486bb12ce07cc838446b884e1b9c52886e91462167c2d08a35147a1ea40718f291912164451488590b862954309862906ee29646bf8a2c884f1abc25186e914621b9c35e8a51084e0d4c1ac8a251f5e2882213ca51013a028c788896718ae236c7d68b6d09990fce6e282dc87d71b4c5a241b9817a0d640dc431385d201c2185c0711fa63212083c8551f4a041a116c6890d1612640ef81e90bfa01c20b6c22d165a041c0b685eb269a077c0f49348845b19f489c416d82da2d14083899521ce1bd4843416d9642041c581934708d504fe1c380e317323ca49d48fde817b02541568b4500d302f40b68c43075601a43d98c9d060a39a402e804f07e502f662183ab1ba601a43d988a1193a0bd411280bd027e3d641c983471ff22d6205ecc4300d20eac3d9850f02660a3c016852b11420bd44018e8b10962404116840907ee27c418980bd001649ea116cc4307561ecc09988a124de33540d685ad017905b66218dd300d20eac3d9850f02660a3c01682ad0a56228417a8a1315b20fdc9378cd5035a04fc4108803103224f4484816d120216b47ab80bd044a17920b6c28f0d021c3439d406980d2374c1568b40817b04cc621828f07561ecc287852b005a208443d881d10b6200c42588a105ea075c3919213017a04bc03f816d084d01a662183ab02660ab464e82f5060a283c0278313161a01a458d853500c60fac185822d23e914d61568b1b0712025418292ef18860eac3d9850f02660a3c016852b193a0bd44858149193247d2034c2ad009e283c1898b0d18860eac3d9850f02660a3c016852b05ea01a4722881d1d16))) (q (q (ReplayFast.packedGroup 6 0x1b0465a4725800a27941938a130dae0d6c1a889e113d207ac5e646d7864e284c3c486bd0d9a1c92002c32714260014331c6c7141d00163318a1b064e284c00289f106ae1e244b38bb30d4a19c404ac7a1141500262ce8a00800b1b5c00e866314361e8c4fe87dd142e1f8c50085c9141e01f4004800700f200144c6896112ce310c47f80951766256c38e8e450d4a1ccc81488030efe3a9236bc32714261cec3c44663864e284c36b89f10cc61cee1a6835913d208ac4f0472b807a00fc363880a8e4b2d7c4fa46d7864e284c1ab8663941e19661938a130a0f00f401f86c70e8e141c5b845358f5227b2193ca0f0a6a286c1938a05007a1cb43a38cb3142e2ecc3f3879f130e27c46b889ec8bfb285c3968a0e8a6b0c9c5028a0f0fb213de3968a1688d7151452d84be864f00f401c8fa513c20c9c4f2846b14361e8c3ec87df0fc227f450b8a01141e27c42e486cb06aa2d9c64d446b864e3e944f0803d007e1ef423587eb09b6283c50080170e8e1b2c3538bb3130e1f0430b84f688d727944f089f106aa11ac507452b8f52282a27bc7ab13f911ae01e8039007e1d1c36586a7177a342a193c32714363e943ef8a011a3227d44ff8c710b3627e2193cfa513c200f401c803f064e28043f58a0f13e21d1c36586a7126e2ecc43889871a161f0c1a783ef084f51844f443278d2a0c9c7dd89fc864f00f401d8617064e1e4c665834706f227a44f883fd0cb10c9e01e803f0d7a283c3a38d68864b304c0f48656863f0d5c4f242c3942e1cb4502410d941e281435e803d0072278486989f10e5a15f450b40c188c2232446f80c08147007430f86210f12258462189c90522173c2b488ff11ea20a45be88cb11be028c02d8147027a16042dc859f08c2030627b87230905028e00e88470ad223fc47a8e1e813b0e2c3e24077951e53845454075821a2a1a039cab5158a272455b40558d7a1a245a6405391c613da028c6392165007604e8a51003a28741c3809d14a2007450e807700ea01cc02a805100a6028c3c990e70dea17f2051c0a3147a28d4060859b1461030604e8a51003a37b450e40a381460274528807300ea014c03b805100aa007450e87e514aa29347118854814702743c88a5081430e0c60c409d80a60154039807500ee01440509317013a1b6451886c1148a12dc35e942c813f17fc3dd409d814202743c4895f1712028c04f879f13ee295204fc05300aa01cc03a807700a2028498b9331013e07cc2358a25013a28a46a28a590f324a2a051c09d0f12257c5c4809f03e611ac51287a90f4228a46a28a588143027403b807500e601540288053149a03044ee86c7014229245b889671af60c9477840a1949a01cc03a805300ee014402a80c113ba1b1c04f81f30142028c3a189d90f290306526809f03e611ac512809d003a2874108820d2176288417988e114621b7c3c4895f17120cc407485a1147a1c942c9409f863e007450e807700ea01cc02a805100a621ac51e8663013e069406086eb149a236c98b842714b21d1429a8a4881830c9c4358a3d013e198c00e8a1d29221b5c4b0895f181a1cac52090a9195e1d046148a55144214ac51487a50f5229643e187c107de184c06081df05851cae36b86630d6a0c7c51886d912ce35ec39546d7863e28c404e87890dbe2932193c31f257228c204fca2d10d628f418f8a31257211ac512832708d6289404e801d143a028404f843f117622dc6938c0d0dae03a462581e714411b5e615859310ee2962331c31f146201dc03a807300aa014402989dd0d9a198c39d831f00e601d4029807700a201544ee886b147a069446d8a590dae2932331c31f146201cc03a805300ee014402a89dd0d9a21ac51e809d0142028c52688ad145a069446d866314b1236e3f18fb8915b11ac1938a2490ef184c3e2486b863e1684518431f863e291400e8be11439109e04e86d316d2301c778432787e2109c514431f813a02840518327145229343638b7112ce35ec3be8747063d0c9e4358a55149a027400e8a1d16e2258405e8a210e5a0c9a435c46b144a02743cc8a59080a3234526476d83d60c6239dca2d08d6289404e873a8daf027405080a30dad1cee8908c792535198e3a386628daf1d1c363866398122dc2320c0e10a8111ae320846b145a027400e8a1d01f228bc6cc86130c52189c52c801b21360fbc75c929a8c8311ac00e8a1d147a16844218a308bcb06941b486f71bee013471d932d01ea07bc038815b02ba504c00d855f1cba0aea235c01d143a08ae07c8ff10b2a36642a2841c813b007450e8347013a28f41158a2d06a228942d08a4714610c9e6318a408457027451e8347003a28741158a21069a28942d0859d146228d407c8ce316e6013425781188457027432041e781c63e840f39042813b0d1c00e8a1d013a28b41a88357144a0bc4510409d868e007450e809d1462167c51a8c99144a0d34510846b1e522ee42fc940e813b007450e809d144a0d340198a20813b007450e804d16c5007600e8a51013a0d6c5168353144a0d6451083270bca08ac51e423b9fba3c1a04ec09d00e601d4029807700a2015411d89dd003a29443678225149a1d1c778894b19023fa2099c3d922090276526866314aa296438e87a1149100760998a31003a28d404e873b14b1027604e8a55149a1b5c516823b00e6) (ReplayFast.packedGroup 6 0xcd45008a2f000a28245b9844501f2255c00d8faf068a2794211808113d90cd60038a13000a28242d08e9513e90cce00480051aea2822193cd7513e90c7e0028a09058703e41b78ce080f31c6c507400993f2001c5098079000a2824004810d13c100260028a09000e284c00486db140a1b9447089f48013001c5098005141200241a9835906b627a44f289f101f20afc7d78097097a0864a358e951c6500260038a130f12089401e803912ce315c16189e9063e27941938a0d13da00240408a1a863f0b0c4f48039007a259c62b823d038a2584621800514120c7c4f883610266285c199891f13f90cce4fc8ba713910c7e01c803d12ce315c18f432793e20c7e6858a0e858700e401e896718ae08fc166895f1712002450d89f9000e284c01d83351ee60ccc4f689e507de0ff44f883c30b3a28041bb890e857312dc82a86e90ece1adc837854283b318a45c1400993f2001c50981d9001108de00385a1142501f60038a13000a2824378807c83b327e40038a13000a28243148b8300f1066e028876919b5043637884b7285901e62cf89f4807f1f8c6344007800a282401f8e8713ea001c502803d007200ec4f3880913d2279417984b513c20d2c36e81d1192500fe03c803f0f3a27f201fc0051412043403c87e713e21f6450d8a0f007e28040038a05000a282401e80390daa279ca4d89e913c20d3c6a98bbb1a1501e603c8a0e821b3b944fa4079800e0b0a01fc007140a1f942fe4007800e00144f38a08800f00145048be3000a28243738007142e2644500803f13fa27a401d87d90fce286c4f880790c2e4a5c4f24007807e27f44f48007068e04344f294591126310c64e819b070a27c20cdcc9b03a634c42e184ac821b0dfc0034079800e0df44f080051412283c1bc89f105b60d1c01e803900760ff4199889718ae1a0c11b403f93d2001c1a3803d00761e8c50d807906f200fc3d58f3680f31e7450b8007068e2794a2c88931ba6355201fc7a70115001e0028883141100160038005007e1af43c6403f807a00fc08686710cd2282c50280790d4e1e8415c8a1a821b001c002803d00721a9449b887100f228140cd81d913c204348698ec113e107660cd86a5126e226400381d9068e0dc4a2c41d9800e00143c8419b93ca0014404800680f324dc44c8871000e001401e80390076066c4f28d0113c2076411e81c5194a27a4198833305f6005c6ff89f107fa01e20ecc005086e001a0cdc937113221c40038005007a00e43c687910dea0d1c50789e128b2342c1b689f0800f001c509409586d640da003c0071436283c3638095033627847f4835906b60d4c4f289f1197627a204ac03f0129066e0038a1b141e066c4fa86c7007e076404ac967176602520ecc00714361e241a381d913d203e49918593148e153431c41d98f1244841a689f1006627920cdca0f0d8e001c50d85a114024c8c4f4819b16e200f401d81d883370d440cd89f0812b350c04a419b8982001c50d80050b4228040d28fb8800f00f401d800713d2283c3958507126e0d341a88353113227944f889e1066a00cc4f689f52326167c4fc4007807a0c7c003819b140216744fc8d9916e6125c30984af16ba17444f2868d00ba2d7c4f686bd0f5235e4505419b800e066c3318fdd1e0e0ae63a38a0e800f1a5401e89f50d9a16842cf8a0113f236645b98a2f0c26189c66882b916ba16144f285c30bf6285c6238d790756001a18fc03d007e281418f89f50b4228046cc8a2f0c4e0ae46de431f864e0d1c6cc8b7309663bdc0c4831e83370d1c07c800519860ae40cd862b0236199426b8596857303e4002801b063e518448c8f3d057224b218fc41d010e27c47d7831e884f18ac9954327807e00f46de42d59772125c42f8540800f14ac4f64005807a00ec1938a13000a27940038a0f09ee281416a87e314361d1c3958659126e2ecc1a38899130e1f0c3e083ef0c26109c4f08dfd13da0cd44f48c2d20b63dfc080915a884f0d4c21342d59402001c00289e5064e0b5450944f7800e00144f2832714261c9450780070fd213da392ca0105ab16746c989f880fb16844fa4007864e284c33189f1064e284c00389e906a20b52003c007142e27c400289e5064e284c01e803900fa2814392873b13c21b3c5078d0b18ae259c4dc473b800a279403e8a05000e285c0f587b7244d1c964f88a13068e0d6c4f082f120420aac3fa407d800e285c4f8800513ca0c9c509803d007e36f41a3835b13c20bc48108a010b3a27e2003c9f1000a27941938a13007a00fc00389f900fa36f41a3835b06a227844f482f1001101f600387af13e200144f283271426281403e834706b60d444f089e905560bc43f8407d800e27e41938a1313e21c943d1807d13fa173c62383a50f4a27b2392c3270f5e1fba36bc36305e10b561938a13007a00ec3c481d992ce257c5d98b891fca1a9203ec3270cc6284a003c3270f5e27c400289e50e76001a03dcf5119f20ff44f680798f4a286a003c327142600fc01e8dbd140a1b5c4b38bb318ae1c94451800513ca01f403d8039000e01e43a189e10d9e08fc11e86a505aa1e0433881d91416215c42e87a10f5221cca578a1b09da0fdc1d283908e8707ac7d0473b93e2284c1a3835b06a227844f482f128c236643e787f08e4b0c9c509803d007e348c6408725140a)) (q (ReplayFast.packedGroup 6 0x14843f688ab0f89043e0878019046e16421bed03300e100663d1803d001200cc1bb8787094612dc2578019066630ec3d5831e8667035c8118116864f04142ca431f803a0014806878912c2259c4af8bb3181a2e24508831f05f62e1450c8405056e39b4299800b1cf10c7e55e8abb28d2298215bc01d000a228417d8b85143210147e68ea91cda14cc73c8085017202dc43d89011bae0e641438fe684eb040c2ca423d8b2e040c18d410f846e16441bb821d021e08dc6c984af1be240fc7844237843a1e1c3d185211b2600f400486130f5608dc25b87870f46148411b884d0b2a469c07487fc846f48c44c28c8128021e22087c7871b26043c0818be90032164ca2384af01ae30ec6f8421d8f3a08dc1ec803306ee1e1c4348319021e040c11e8097096632b410e8e5d0a76152427086870d761bf211ec23706ee21a408181990f3218ec2c9423780661e641ec803d00120ddc3cf879b06360c6411b823d0126295c828818908a108f631d8dfb0b22035c25184b703ca40343c491311a6a47047a34237812e34449cc422f81ae0c6a076c2b728c502761c88399027a40aa03cc3ef0f7e3bbc228403d807a01e4312823680f32a7c11b801d007a08bc55680ed001201e4623839d21f22a742b4878912be30344b088ff1886268c18284350c2618a42d985b5155e02748044237807a08bc55680ed001201e4623839d15521cb40538aa280f308bc5568079153e173c6c98a9c80f300f43128078807b08bc01e85c31e523b7a01ec22f155a00240768c47073a00f2076c03301da297a01ec03d154108be1ec90f9153a16740038aa0807b43e45d140099b2600241a9803d259503b63708aa8807b0694076803d21f2383480f403d81da00241a9803d153e01e60d28079203e001c053920080f315842f6865e807b00f40048353153a001c5568079155e173c30f86212402001400e80ed00120d4c55486e1000e2ab403c8aaf0c7a268c01984c1014e0e7480f83c30f66141424a926d12ee25e44b88ea31a4635ec606889f154a525c3a38805010a2df40fb873511d621ec5ce8557024e1df438e822f1ac6484a053c1a506ee0c6418d81ed03ca035c8638487095e158423a85150cbd00f60048353153a001c5568079155e00f40538a9e807b03b400483531552001c5568079155e0ddc3c38195154a480400c8747187608dc2e182bb0ac200f211bcd4d073a325418d84ff01ad029e0538aa881db00241a98aa9000e2ab403c8aaf0c26364c54e8625153e029e2e7872d1546029c1ce901f1a9a12543a38ea31549029e1bb8319063607b40f290c701ae1254257847509f6325203ec4b70d7501e600381a500660ddc3d187e30c523dc43308561203e43e4012c60f05d5002601983771b26299c2ce8a6b034a001c53b802514e60024312865f0e5a1584536803da03e4cfa004c0331b26299c2ce8a6b034a009400383770012197c2b0901f014e4cfc5364009806629a452f8d9314ce167453581a5004a00e453c800714ee184c00480331b26299c2ce8a6b000e29dc0d2802514e600e453c8a6923be110c309862b0c4e006c01e837708a20af415b907314be1ea438c8a6109d636b450c403d87de0b2416087c5130623fc38e85b314e213ac38c403b834a0ddc33084271c4e189c2b0801b203e4d0a01cc7e30c521982012c0331b26299c2ce8a6b000e06941bb802514f21e8c5ed87e30c1e158480f82ea804b00cc1bb8d9314ce16745358a73000e29dc01285ed0be2407c3968a6d03da0c62012c03314be364c533859d14d6001c53b837714e629a43078025014e29b418c831b218e079428d851524b6035a012c5c3073a407c1e189c90a2a29844b882fb080a3244606889f1dd60e443a0890514e100261ce83c3139203b45304007834a00cc1bb87e918b500160028333140a01e42fe400593ea283c11e8a1b00f2285c11b8a01000a27943968a0500122ee401d89f10a820f5487c4005800e284c11b8a0100fa001450486df004a281401c874104ea1e24783895f0c262e242c9859128b212ec3588a2f007a49e213ac00714260d6418f89e0807b0014504803d04ea1a2c4f686eb010100e60128a05046e280403e80051412002419386250c56006c01c93b10a06020429a4327800a28242c98591097603dc01cc009004a28140028a09046e280403e803b13e2006c9d889e1010200e44f681c523ca1054824423d93ea08dc500807d007627c40028a090fc630ac314819d207a52543eb4025800e284c03c8a17046e280436f803b13e20014504823d13c20c7c3c4896112be02f45c489ed004a516218fc03b13e2001c509834d193227a211ec1d1007101f60028a0900f7189c9c4403d838a077c0f289e113ca00e60038a13007a00e43728359047a2ffc788407980f628040028a0900f200246ba823713e901ee01d89f100121fa42fd87bb00f2002401d89f107b60f742a04079940a1e6c03c8a0a807701ec18f89e90012001c5098005141200ec44c896b1c22448450286e5064d01ee03e89e08077001c509831f13d20d4401e803b00f501f6004837d13ca01f40f38a0080fb0024071837b000a282403e810d285a2d747948859146d0df6507800714260c7c4f4835128b222644b58009000a28245b49121140a1b7c193431f863e286c0028a09066b1f546cc431f863e) (ReplayFast.packedGroup 6 0x16d42d98a190ca9019e1a485031a4e019a3fdc23d014d1fe60f880a68fe31e7c00b47ef930a1e0449947d3859a0f4c229401d803a1f4a3eec01d1d151f3e00e89c48f6f00746d94551803a39ca1e0c01d07810016002801d0aa11e56002801d1dd10ace002801d05651d66002801d1f610aa600e800505511cee002801d19b91cae00e8005173d1c96002801d18dd1c1e00e80051bd11bf6002801d299d1b76002801d18490e8600e83a08dab00745d546b1803a34522b9c01d000a15ca33fc005003a19fa352c005003a339a347c01d000a289a346c01d000a50f2331c005003a308a29fc005003a14fa32cc005003a3c2a32ac01d201106ee00e81ba8c9f00746e1462b800a0074416460f800a00749934607800a20022fec01d173517c600e8f3880cf001400e80668ba3007477d4565800a21f22a1c01d170114d6002801d254514ce00e8005122114ae002801d2521145600e80052529144600e800511b9141e002801d1d1d140e00e80051c5113fe0028d8889ef001400e875889d700745fd44df803a001443c44d7803a401a25ac005003a355a256c0051a9512860028ba4804f00140134487803a229a221c01d11f510de0028f56884f00147e54421803a001440b4417800a007482743dd803a001474c43d5803a242a1bec005143d0c9e0028ec48643001400e8e7880230014008431f800a1fea13ac005003a3bd2131c0050ffd08f600287f8846f001400e8b7c843b001400e882883e300740028824837f001400e8804836f001400e881e810b001400e8084831700744014183803a208202fc01d00bd043e00e881c820700745ce40a7803a2062051c0051bc501e6002801d116101ce002801d04c501269d9870714d900f69058ac28077447419e4025a3f62cda00cca9d156a521c50c40098092006425b8ba1000f012400c84b71a7a001c6c9803d001200941ce901f0786158401d8c87249e03a42e1851b1d46137c89586bd0f12311c4af8ac517123f3201dc195096e189ca45912b20ae1af43c4896112be310c6068b89137a01ca012c0490032001c25b8d3d1706184c313948b003644ac00c84b706ee00cc0048049034a02fc35e8f070e821aec71b90a71881006602481a5004a189400c8590804b0124003803b0786009403c8651014e494203cc049000e0ddc01d83c3004a1f8c0d28d93001200cc03c8561037e1a3c32f87890c26189c4b0895f0036303420a810f08a22c4c5a5940728de03b449040798092001c1bb803b078600943f18389034a364c0048033269e40348958deb0f12259c4af8d7b1766303408782bb0a96040c03c87c31ade028c6468b868147001480689cb14e62c345988b272526028a03cd00d00f21efc8f48b26821f184c081c7a9241100ee0248007007a00240198183203e040c087878912be2e240c580a7004a1f8c89591a7063e38647e64025800e06946c9803306ee009401d418b8c9e195401d410f834a00cc1bb86bd201a30ec7038332820701240d2803306ee043c35e900d07ba040a087c009007a364c0248007034a2f6c0878183203e00cc1bb8789031606dc30982bb0c1e0df20c5c78912c2310c0878c47031601cca3781051359060e0248007034a364c01e800900660ddc2b08bdb021e060c32f8613037e1e244af81b7181a311c918946e837f403424a8102836f25844af88ff181a48c453c8b13158e2cdca03946f0b6a0bec1c58b8c8307002401e8d930092001c0d2856117b6043c037878700660ddc2e1851b0206311c1ce82eb0c0e029c37e9345063d043e5a18ac5166a2d2c082c4051919040e35e900d1876137c25783328093364c004821d021e01241ce8103043a00cc0048d93021e012480f8105092a3a8ca00411b8dc204263678b30820b04147ba859d1c9504161ce81039762311c8a1404986ee0c64082806f00660ddc02481f1092a08bc25784750a221384193831a8093071410e810f007a0024019837703ca06fc0de811b1fb2042402484a3096612c418f863b082e060c1cd4049a01a184c024878912be30342ca8103046d012631c84210091042625b859523de1aec07b87d10c7501263c3900d0dfa1e24084944712ce11440248c57059a09040db411b837e079410e84b1020a01b4087803d001200cc2c98a570b2205fc25184b709660c7c00d84150735041613a85950642043c08d823d01ee18ec72e81051fb10c862c88275821e046c11e821d007a002401983770f0e128c25b84af09660f5413a819f00e2164c081902303c20c8213ac78706ee0ccc61d831f0b2603dc00d841504e90f561bb863b0332062413ac7ed08a908f61bb823d0c72108413a819f00e20b941ea41098b2a0424a2342758c72108431b8d9300660ddc22882e50aca01c406f81170642163c26f827507bb30ec245833284eb3ddc0f8423d9b260ddc2c88dfb0b2612cc8118c3b0942159427481050635046e01983770f0e046c0cf807104ea08f40cf807106ee18e4172842107ab1f34229427583321af4087821d001200cc1bb87870f12257c60685210fda08f4309863b0f8a12cc1f782750532114a11ec23d096e134442f86fc84eb09d4190411b86ee0f5425784b309b20ccc08d811d01ee037c00d807105ca07848de845087ab1af410e80090f12257c606859106ee184c11b863908421f3422a42378f0e)))) (q (q (q (ReplayFast.packedGroup 6 0x256e11b872f02051c4e389819691d72bbc0988b010b3603bc58f41f98e9e07e44b945599942156227fc4ff0d0915660f88558910313fc36a4713836e21422abc55700be23aa1d1c669179e344a098c6e301360e8c11293471f1e360ca4d8aef0d7a1c4c556895b163e1fcc21a813f152644e417986e316562cd4334809b1ade2d0c4e987f11d5626144c38d2311e235ec39881311c2612b42e6888105b926366cc8b730c26128c52187c08e270e8c6c1809b12b61fcc6dd8d990e262dca4adc3a312a34d1c07743a38746253e1b98d9916e603e477b854506821b160c48086874729dc3718b2b01362d2c55683a3166a07f44a7843d163e2d0c65989311766261c75593a90d8a2a4a4a7c3a30dc6026c8488b4a8c871ea40a143a38c861b8c04d83a2920b1ea48ac48598f262f8c1c287f28dc7253c57786e31602254496d46e3929e03bc5a1894f15de216498a8a770dc627fc58f895b120a026c5a58e7d28460e1448a8d2a920b026c3d487ab28424d6448290fe92b73f0c42ccb43129e2bbc04d8b4b15b6254458f87f30f1a2f8c35e86f5166a35bc53b89a5123a2b1442c943492a303bc4a7c09b12674c2c4294195832a3c0a3a5d09316690ce698a8852813724cc9a3809b12663b1c3f0874b129e346419c494f81363c84499494b8f4a2b1249eccd7190633e204dc7a10135087e3d48ac4837b06f410f49339266231456d49338e962cd43d08b3d0ce2022c5778b430d9210d43ef8b1f21be3e944588a77125e2ab23a5cb430e962cac38d92ba8e971b9c23e905709761d2a492c6e71c05248639a8102923f033406787fa92332b5c1a88aa892230ddc9e1455b81c2124a272cb83096e18d4a44420b86b2082a249c38109c90dee026837b00663ca46908e3884171b6c0e88c1c823301341b781190036083c14c8071092613a428c858481eb03d45ba4119809a0dbc2ad80710156122414c820b24f2046214cc2590532096a2adc4930ab613a2487c4b30035242e3cc8b10920b07cc1b6901291fb1d3411b48df83e21b523f8c8df0f362c343f88e5a91f71e7c37648e58f42022a46fcb0d0fe2527a43ccb8510e11fc62d58acd262a0f943f885ab159a1fac58287e110a621e246ece9d1aba3a5a1f2c7f10b562b343f0810711ba1bd41f287a9002e21540408a8487cb1fc42d58acd0fce0f9246ec5ab1f822b322d5c7f10b56041c3ec8ed9162122c6790930113fe1acc07f45ab961a22c43de84350fe21fcc46f88dd068e16aa46fc43511622c444db87410e8e2c2437394a70d6a118c54281f3153e506c39248dd886a1fc445887bd0fe63e9446f88dd1e4203ba46fcfa514d222c458884350dce529c2318a85153e506c78a48dd96121d1c53486cb153e506c0fe8d3b0fdf1fbc3e148c98f525372458c4350f3e005c3f887e5161a1ef47d28a6911622b8443e89a5160922c67d281a090fb1e6c04547f18fe22f8c58447f1a65e29a473e8acd114e041c45883fd136e07f43f88b110e4a202454247f18d2a2b34534834f161a21f43f848b1953e329454288b116222a7c6f988a70f36022c0838e7d159a2c3453488c9103e005a464c8b10f3e2c42458ca9f1be6229c0838b0d194a1c7437688ad8f522c2a455c7bd1b6d229e5f188a687cb0f9458848a79d222a7c3d08b0b161219c43ef8b051cfa2b34586808b265e29a4365892f1d8e2b8244bc71d162121f617d84051a7521e6570859b15e521de2cf8ae090e30874431820290d7363c24c8e568d5b249438c86ad13690aa615480a690d3138ca1c485f89c643aa329c88317fa2f8a19cca930ca61e9419c406186ce07b403048599296251c6918c0d24d10246048885586fe3492426c37f0f26124c26e8b6090831d1c3cc8106905b2ed485b449f893e2022414c8c715510c9637b8324904b1bdc19288668f73038c32b87b9103120860fe880a903f0fdc76b8c44903b2b945688d1b1a3e247240cc37b2169205e3a093e89017354c6948dca8f9307a4609475d81c60d9442c475b9cbe441a214c42928991a5e283839881cb039442f80708c574acc54a45cb8f3e2ada0a1c08b02850d8e1b1859d05e22c622d7c74127d24702278c34d05e61d6c3ae897712e2349c6408c0d0f12203c34d8697043a3dcc4788841017203aa0e6c1cd077600c220bcb3b151a0d34553439796922cb48688b368287433459d40bb8f921e645a4879f158618f44948b0f0112273c45088ff127202ec7c4871715da1c8427984f1082e1f041808987131235ec48b81430b9616bc1ee83988287155432681430252049c315855082870e5c1cc814307b91f263cc8b490c7a24a433b86791a0a260c47f80bb082e2bb205dc71b165218f43cc8929169202ec4708b32882f2c3c58e85550e3a2d1c390871f139e1e7c3cc8ac31692141c0da84f10f92172c74f87830ae23414654831f1306050c20b90148f93029c1ee823d0f920c0c4c188a1073106d62dd85b7095a172c08740bb9d12022470489851a46350c6bc84c1094602ec5af86f714ea07f45b98aaa817738244c188ff161e273c57f8bd9046a15a42d98eb709e602ec0da8c3700222352402ce6714ea4b5c555452983ca2392029c8ff18862ec438e87b30b6a16cc39a8733027a119c294805f00a5200e131821c90030ecc9d747ff9c422be23fec6f5294119564818977130a) (ReplayFast.packedGroup 6 0x10040c58851032d1be67ee87c086bf0d7ca6441518fbe041c33f8081002e1be42e18c9b18860544554874b8f5205e237cc1070102005c67d86f91e8a2aa237cc3b505e60ff437c802d1396480c4cd46f99d8614fa33fc6f90cfd1c461fe87248df33e940298afd00a61f7c182871d1c6246b233fc0531bb916ae17e864903e10cbe057832e80af1f7c083904d010216aa029c05701de014a02bc0530fbe24cc02b43278f52438a02bc0530fbe30d400b810700ae4d1c040405780a615d43d787df00ae3eaa0a8c2f307fa4bfa090c7df00af31d409040538026014c3d086f902a2014c7d9832702a2346402b80530e9605447d9871118ea19fc3b647cd805e00ac2c0476d8bb21ecc4be880d0c8e1cb4551913714da0d3c220474b80a60e9467447118e221e94029471180ae054418280530f461fc42ec80170b363ecc39687350e664c143888f87253a346456447118ad225dc4b8892b11ee230c38885b30b6a3a7c095818b021e20e446580d11abe1602388c86d135d1bf654d8ae714ca46ac574415182a2014c35ac6fd151d054602988c50eda1c4435a80530f461fc402b87cd00263e949b1874b02a20d241a58a6282a317640a88c9b1e990546179856912ee332444588f102a219cc33a8f4d0bb2223c066831f1026166c532804b1a191f363b687110cfe014c3d187f10ad2015c2ec8e01068e1bcc009930b0f4232541798cf729ad1db638886b50cfe015c2ec8aa50eda0bcc56983b5069233040e291570de61a2a3b6c8c500a51d2e33f805315521c743d08aa68e233b8c02946fd8f423b2235ac053042f1e8402886fd0ed21e3435a94e30f9a085a37ec6e713ed1be602b859b25c91b8e3b38769003641bc6ec469d897a13e42cc467f80a63b8c02988c51161156656b83278f42445a029c05300ae1ebc2ba832706ce120c6f693392945120e1b387af024227fc65289150fe50c9e19380530f5e3a443f98a0d17890c9e02983711bda015c009872d1f4a4bca029c5750cfe014c3f88f030dce1eac00b8fa5260a048a029c67f0f5e014c373885880a7015c2ec81070ab2260c62186170ad223fc2d985090f660a442da813d0cfe19f42418559130a348c47b898300ae041c30b85690b5219fc19387af0aea17642c0859b00563e9454d8ae715d629949b1874700a63fea241c02f08c2017c46684828ab3015c0838617064e1a7402b83270cfe041c373859b1f821562241c59b09051afe058813b02591a763e091570e8e4d9a33fc057064e4d9c2cd8eb28ab32a6c6a98ac889031564326432780ae4d1c24083268b5730d400b4327820e15d478187f10c2e1ebc2ec8853024248047d582f3002616941a58b870e5a1d1c0fe8821137e35343e089730e6a1ccc1de8989081610342a88327119d12063d7869c859f1db46b98495203d015e02b8b7b12661e84989405796f6015c1c285751106231478181070fe20b3c58d40759d2e1e5202bc05700ea2c6a02bc7af16f616ac3738b1b09021fc43d187f300ad16ae2ba8f030fe2120458d40758e222a1c56787af00ea19fc2d587a30f56041c3f980171e920ab445c8da5070e29aa03ac5751e061fc42b482cf164222c47d287a100e919fe1678b21159e120454387110b9e3e94535878511621e949f044818e220b3c59085cf15c64ce45359305089a25dc3d28f4a859f120454387af059e173c30887af0f7a1fcc56789bb265e29ac37e88b1154112063d787bd09020b3e33f82cf12ee2b8c3888fc10dea1134535467f8f5e18443de85691f821bd43738123002e28343d48074859f173c3968b150e3a2c6499c87350f661ccc535837915c626ec3c988831ec6113458b89850c921f0c1678b9685df1f8476342cf875e0f72088c11101dd06be3cf809a832b1f7c08385910b2a184c0748d6d0f95044604d813113a24be44c886f90fca1e443ce879f022104c64c886f30fbe041c3cd81310f3e005c2029204826306bc3ef89910de61be43f28791068e04c4a25879b21de1af40838195167229cc5548a8f1b2e07f41798d9a832b06bc3ef89910de61be43f28791068e04c4a25879b21de022c083819514e22a9c9bd8a8c832b264437986f902620b3c0d789910de61f943c8834728961e6c877871b270e20b455141318fbe06bc3f28791068e264437c86f30d7a041c3cf879b002e022c8778dc10262065459c92d114e64c7c55441959ae226141778d27236504c656a8ad715322b4c53182fb1059026e475813116021b8c595809b16962d0c0ca8b1f0d3a2cd47818eab133a19fc35f87f11762261453b8121238a24ac0ea8f648cff23ac63a8a930cfe2ab4179809b032a2c7c0988b010dc62cac59a8f031d5619a43f889850ad223c233fd01d11d50656475867f203a23ac33f8c751526313c56d81311602026c0ca87f10ad21b8c5958b4b155a339417983490e9619a473a8f248cff04c4580809b11d606543f8856916861b8c5958a7702425194549867f155a0d2c17988e7166a35bc3348c3091cf2ab4475809b16963a1c84987eb19c919fe4758ee5064604c4475809b02422a4c3718b2b238a2d0ca328a77160206543f885690c7a13045a589d3166a35bc04088e7192e25149e887310e5e11ec48f867f01f62b6a473c669126225244c1880725261f043e186210e7607c416d88e7268126b617e9457046d)) (q (ReplayFast.packedGroup 6 0x6940718d25179a353c78e829d1e5a27fc80f8fd3089615847134951961a03d448e82f115e625444c0c7f1161e0d6c0f38a6885e3247407a898105e1193e74b81f10c9d26063f88b0f0b3e214c57042f1923a03d41788acc923b03d43f88b0f160a2474534835b06a62a7c4c485db0c5f2b340718bcd0c5e26024c4c7f1161e2c1407a83470b3a3494579497f93e603e415f946120f638942cc491d8fe22c14587891d0bb52546566872d10d62c1a48ecb050fe22c3c30c837b01e9046633488070e5503d63f88b0f150a0d5c1ac834d14d224744a88a9f159a25e458680f50dee529207ac55b0232066407a4979960a1fc430c8b0e92a31fc4587834d153e0d64534835719322b3248ec7f1161e0d3454f835914d20d5c5668af301f2153448e89478972366248ec7f111d72c3c463c59d1609229e78c821c90a740bc00444739bfa464c465847315e51ede0fe87b69053214c582481b9036258405e8b1110520e2421a94b51fe5214e3f88b0f0b42210c5704829873e1fc45878357103625ac406843b05ea258464e830f02822c34622828b19a622841c8916b035a058c05893e317a5206e58687f1161e0d5c7fb878913722c2436f8a69021a2b82119c39f05ea0d5c4c289831316222c64088a1101a334c1878789072245ac21d828b087208cc0a082a302c602c463e47b58f322c4a291c7f1161e1e242cf8ae1021a2c243638b0c85e31fc4587834706b60d4453482f1153d11d65c18ae088e71fc4587859f00122b82233c7a31da500a61d287f1161e26dc37082db06b6311c3c4802912d615d440687350e6609041ea435f960e1e8c59641138702035408942298dd212dc0809279091611cc23a41d58ba623aa0bbc261019241020a8c22902ee1e2c0ea8a7b02a22a6460c835f0dea48021afc1d514f6054454c88c5155e020400b87a9045205dc3c581d514f6054454c8c1925f907560ea885506be30f424f920086bf075442a8aa304522aa479487b9215505460bb81d502a21bd45518aa90e5a439c5564151886a08a40bb878b03aa0e1c700888315522a940a88aa108ce1f645578747118e251c606835e88cf2aa45508cfb086a268c55687f3076a1e8c54f85c9193625e44be8d7b101a20a439a944f119e1ccc0c98102870f2a8c40d90ac82ef07540bb879286bf509494087f0845308a454d8ec715522a8c3968aad0f3e08a454d8ec71546202453d8d8314be074473e8a9915520b6c3c883470f321ed2114c387154239f46c1878d04522ab43ce8aa9153e0d7c37389cc86bf2aa4260879b0116231c4a38c0d0f325092114c4c1070e2a844048a7b1b06297c73e8a990f1a08a42338aa90e3a2a9c291835f172d148e54c8aaf18ce229c2e48c9b12f235ec4bf446793ee119c3d08aae88cf20246c189f7070e1ef40918b96845308a43c64387901229ec73e8a990f1a04440a8822994461b9c6d441d5870e1e4448e8aa3153a014c5568aa902222a844d187e70fb22a645578951154a3c0ca2888530e8e19a454f947723e62a6c2b49425268e26144c189871316297c49588f71a46075447f8d7b101a0b6c0fb871b0d0a160465989590b6a16cc397877d0e6202c4114852308ce509c8144951953a014c1c38111154225d49ae491d870e380454d8853953a014c48e4387953a014c5568799068e0dfc53d838714be2a740298aad070a254454d83e9154607445548a9905b61ed454e8053155a0fa455187a9215d1ed654c8a7b152e370469f8ca282ef0e1c52f838515320dfc53d87b5155a05dc3d18aaf15521cb4551835f1aa905de3da8aad070e2aa43968aa313124c24429837f02ee26261c3837f14f60e1454c87b5155a2aa43968aa3153e0ed43c68aa10fe617243d989791af63ac44bfcaa911ca231a3dac7b51037206c55147b58f1a1ed406dc0db0b0d25463d7891d8222166c550481b90362aa2096cc9b16f20ed466082d7062a1e0c17b85b50b66353409d852d0259245624c8c4c920725fc57f48eb920650fa1fcc20107f20cb2473c96b101a257c5c483fb02ca10ea467c7770eb2059e21c8167088109f639a86a3021e06ac4d4402986b626e416d896b101a30541ad82db137225ac40682410dc2259c3998c57005238bc39a81030f62213c2208167032d09061dc827c805300a40168240919b065c2204039834a00e2465c1a506ca0f0c20980f090eb258415684df150921b658b8d1910aa4daa31fc35107fa0d7431f8bf486bb262c406835c90b32c5c2d0884315cd05460a88110906b1f7c58b883515f2014c59a903b22ad20d63cc8ad310aa2a2c7d28a6f16621f7c58b87a316122cd42e48c9b12f235ec7588ae711ca2472410c2f310e9204e04288848fcb3f4c433476d92be2e2460689611a8a07d415b474b935a20d464d897711160ed4096800b05ee034c187412d993625c446187c50802515c1da89ad043a211c25685b50d7e098417c812c8cff19fc2ac8adc8cff2b5c3d782530f7a4e943f9878d0dea017400b8e910e950f9698087df0341094e0a882530fbe041c04080170f5245ba129c1510cfe1ebc11693a482a325440a887df020e02045cb415193ee19fc0a8822d8dea08b20a8c67f076a1f7c083863d060a054404080170f560f943d4825300261c744e38a7106aa0b6c39a87330df2260c4c58c43101a461479a8f050baa) (ReplayFast.packedGroup 6 0x1862014c09f159a00a4542881b156e2c343d48b0b0f3e225a014c09f159a05ac5348b0d0c7a01d4588802904f501d60b58a690f321e7c55b87f1161e027c566835b161a26e44b5880d12be303416d863d162652d403a8b91087d05ae0e08d99161a0f6c584816b0f322c4c04f842c82d72c3458894a502d6318c57043db8fe22c3c1ed81c1170621da0b5c7f1161e167c1ed412f87e20e7c179896112be32744508b891de633c46d7830f079e0e4c066816b025e2404424856b04c5112e40d8db687b72c341ed8b130f32119c58843178796126434883170b150f6e1ed8a9f038236621edc3db15c21fc45878b0d0dbe027c56683fd06a226dc2258a850f12257c6408c0d0d1a3bac797444b87b62b843f88b0f161a1b7c04f8acd07fa0d444db847309d61e242258ab688e72bcca2d8b10885b1fc45878acd153e0d445b8895f181a241a1edcb0d07b6396c5838b0d0e5a11e21edc3db161a2bcc3f284971612027c56687f1161e10b4534835b0d22027c56687f1161e07140f68a851cb241047fb8b11019225841da8f5c885b1bdc3e443db970607060e08613013e2b3425c8629162611cc58883db12be303444e87c50f822adc216941a87b72c3417887f1161e1e244dc8b710aba0f6a216c7a916161d44584821b085a0d12263cc6d0f1111ce04f8acd0fe22c3c3148b130382184c3cf8ab7113a206c4c28a851a4e3204a308a9f06a236bc0f983db0f110706309809f159a1fc458783ef09720b143148b1307b60702163c7f1161e1b6c36086d914d22c248258ae08383070454f8351057b1fc46a88b0e8383027c56682c508462adc40d8faf150903d61da872505e6131a04fc7f1161e027c3a08b0d01ea184c0e08b1308e60af43f4865116220bc43e08f07130a1b8436f9475190229a457088670a462bca15ec1a50fe22c3c0e08b1301ea184c04f874109720b1c15e83db248e11621edcb0d0fe22c3c37086df0d8e29a45708be11611070607a87d1013d03d60e083db1626182407a890a8c130f6c58981c1150a1fc45878b0d0c122c245b889610f322c4405e88aa8c130f6c5898b0d013e1d847f9878e87b70f6c58881c1013e2c3438e8b0b0e820bc458687f1161e2a144db87a9156e1bb405e887513061e245b88b850d7a2c248308a9e87b706940e088fb07b61fa43304473859206242a4801a88330bcc754409f813e2c32189c6cf0eaa19c44038d971b4238240ba873a829b0bc43f88789161d027e1898b110f3e027c1898b110fd205340e08a850fe22c3c1ac8a6907b6389a04fcab706262c440e08a85013e02043da409f86262c443da809f06d22a7c55b831316221014239409f844a0704542860906262c443f484190346247404f8a9f1cb6182458584190fe22c3c9f48c1f161207cc3638b71181633d248ec3131fe62c4204fcab705ea2c2c3f88b0f1faa10147b48973191a027c4c28983073a222c64088a1061a2da49f3460988f20c4e7698b1329ba07044db8609123905361898b11029a24763f88b0f05e22dc448e460990ea18063d48ab6829b05345898313162207044db887504f7232455b414d8fe22c3c1898b110832070454287e304f618044b0814d1b6918063f88b0f05e22dc44c089b90abb2c241088a6886271e64589855d0fe22c3c18981c1150a2a7c1a687e9083206941c081a308aa15841e48ae1156e1e6c36f8b0b0f12303c7b44313838223ea0d1c7e909c6519c22981a3062515763f4841903822a141b581a5125a1154a338799079215745898ab701020b9c4ea44198fe22c3c0e08a85083203d41a6835916222a7c53487e9083a0f6c713855d10d10f6e3f485fb0c0215fc2ff83db0c11106620c899116260fbc3f88b0f161a32344d4891d96122c343f8891d161d26a658883ef03822a1431e89b712be21d46068b89156e1f0c209874f153e0bcc4cece6d0f292646586841916260fbc239c7f1161e3234584847312be24763c486df123a51d24c4cc0f16d1107e20a947e88330fbc0e08a85083e10646d38ab70f322a7c3f88b0f03822a14588814d1126258419681f313031fc45878b0d13722dc43c48a69161242a4a3a491da0aa2b82267c7330ff111e63cd8b1088e730347758f2a8897257c60687c30f523f520e0c1c116190b3e3f88b0f0dca1b3c36d8ae1161235d458341c18896070454f87f1161e11e44c08b1305e211cc58482cf0f12257c5c48c0d12c2310c4db840505f63f346398e6d01d20ddc0d284cf0c9e2bca225cab7119211e20e0c44b03822ada225c7f1161e11e44c08b1305e211cc58482cf0f12257c606844b0f861d047ea94610836107483d855392c633fc27c946a859f1fc458782cf28e9112e1b087f1161e0bc44db83ef081241b42a98c2d14d2112c4dc8af312c2257c6218c0d0c9e147c8bf447388f2260458987f1161e0bc431e8c8d08e62a7c1b081c1156e101c17887f1161e2dc44af8c0d12ce2ecc48e44738fe22c3c4c08b1308f20bc45b8895f181a1cb45838f5f08e62ada4c0ced308f10b3e3f88b0f0dc21b7c5348ae106ea0b3a23ccb1112a22c1c3cd847892a325440f68fbe92a30f641bb8318923b0bc43f88b0f191a1d1c36383ef08121f0419e862f8a6607cca2141c18f520702225c361086a349431742f18fe22c3c1a380f5123a0bc45798981159a25445348353153e))) (q (q (ReplayFast.packedGroup 6 0x2ec402989b314ce2a0c56582f30cb21e94163410b9f4a1f7c21e81a101dd03ee81d83e881cf2be48878a67159624bc56f40c39f4a014c030809101862be48c58a6715be030c0298af90da21ea457d87ab0f4a041ca438d788123039c0118491099627ac2c480c910aa1a24379810b01221e7c07d409180de024207dcfa510aa170c06187a9013618343d1816d0be60e1409640e79d62039c7d28c3c81cf039c07d81e304de1eac75887a5018601847d28221012e024c25f8591021618ea07dc0fb01ce1eac014879f0136030c03087a5020e1ea40a880710a821264a198691019207140ef801321c60bcc38e8a7116320d2c30b8311187e4822096c0c300c205440af846481f71e7c04d80c300c21e940838eb10f523e9407089ff0b0e056408e838502f2004a073d0230186164c2ca85451d6212fa061c12d08ea0ec407d83d10dce3dac345849912ca05fc1cd80c3277e1daca0a8586818703ec23a83b107a204b4373868b12ca3dac248817f07361e7c3c687ab01ce030a0bfc47d085e4e32061c17f0186164c417942887a31ea41e840fb8f5203ec1e8c9f7035d03ee1d8812d0dce3dac3458499039e0a741e983d101f6161a1d8c12d0f521e7c04d8479076227da23cc79f0f4a026c3d4865313ed11d6a6684750f4a3b9407786ef0fe61e3223ad0e7025911ce38e809a88972b2c541834926da20041f6c2bd01a60c9e7e380ea862f152429e865e838f365433f415f911e19fa030c7a500c103ee0af83ec80c306bc50680610f5e44f2030c061186a1b9c231406181f6094c61a8327025a0d9c0308fd32692079418b831880c301bc030412d8f521e7c04d8053191d049664d83b506aa25c46a68c0d11861d5c3a585b50b6604b44d6812509e6071c18f43b7931a2b92192c02b005a0c52167c01715850b1e0838b4882ef13cc27787fa829b16840868af0813f0d5c757407583a2082c18681470da900a60148177161500a616383250e0a00a42e18475283900a60148b050fe22c3c2d08ae1029a2a141638b11064a01d456683b506ae027c64d8c47059e29a4414810d153e0edc2788b0886bb1f0c1ae8f6c876f05345428075159a0b1c58883b50fe22c3c04f8029076e2c120bbc1770c010ede54f941b0c7e3db2197c2030366003c27a42c782ee172a0a6c177156e1e7c0a642bd81660cba0a6c7f1161e00a458285db0fe22c3c0148b0500ea2b3404f82c728362c4454f835102ee2adc4db80e31e522d742e1851b0796463415681c514d20b3c0a682bd188e25844b3895f076e310c62b8c0d054e145439488ac858f05dc55b87f1161e01d45668365089629a41ad8473269e0b1c58883251b3a038c1678499073a32c42c542c786ca05dc55b8473058e4d3a239c177156e1e7ca158b0682ef1fc45878075159a05dc1a8835b153e29a4225c075005220a20bbc177162201d456687f1161e00a4582881b150a027c2ce85a115e62b841bd8f2914d2293c3018b07132e38446ce876d153d0bc61b289972956502a005cc7305f60adc005832082ef01d4566809f07ee00a458282f1074a2fe43e2835d1afd027e1928177160e027c54280e300522c143f88b0f0b42410457042c78fe22c3c0148b05122a176a15ad461085203e431b8cac84f71a946a141778fe22c3c0148b050bb601d45668ff3162205dc1d2827b156d05de04f8a850fe22c3c7f98b1105e205dc53486db1cd6311a156c0e3128105de3f88b0f013e00a458285a102ed09ee7f98b110cfa30d20bbca8500520dec570409f80ea112c566407582ee2c2403a809e8133074415340758132061c0bb80751611026630987f100522c3c1638b130c76147c04c8b0728ea05dc3f8802904f62c441788b0f055a2a1458289b7029a0af47838961056a310c39c87371c8a060c4a187230e5a1d7a04cc029058e18ec2a481771612025c3f88b0f160a026430c42c782ee2c243f88029161e2c1431c8769058e415430c42c782ee2c2431c87690fe209ec58882ad150a2c3c5838db5017a0eac4b08615029a29a410882c684f705dc584847904f611cc0c3807580522c143f88075161d11ce0bb8b0908f21e643f88b0f00522c1431d84bd2916186213dcb0d160e1e64589827b0f363f5213dc7f1161e1b4c3cc8b1308e63cac3f88b0f055a2a146828f07130a0d34640827b153d11e60bb809f161111ce0bb8b090c26027a15fc21312c6107472741c18d461a9c33984aa82ef05dc588879f03822c2c0bb847883830c941568a85156e0bd43f88b0f057e2c1c33486c102ee2c440148b0508e6259c4af8bb3181a070478f81d103963fcc3a88cf5292e38f47d1887883830ab454287f103822c3a239c7f1161e0ab4542878903830d341ac81c1153d10b638f80a6864b10b457942bf8fe22c3c01482bf118e2bca15fc2bf156e05dc58882ad005211d419284678f32048a0bbc2ad150a00a458287f1161e0bc42338ab705ea02f41d5859d12c22bcc0a684730b421b042e18ae102ee2c1a23ac029160a1fc458785a110ce2b82239c7f100522c14587814d0b421b045708867160d119e4648b0c885b1fc401488ea87b7102c68b42ad855a0c8c3f88b0f00120afe0148978855b2a7c1568d990a8a0afa156cb73153d09ee3f88b0f0f120d640e0c22b14d105ae1568d66813f00a458287f1161e168423a407597d2) (ReplayFast.packedGroup 6 0x200416387a300521724602888f12ee25c401580c91116227ca19858919aa1274a4d812b08ba181c59140ff802600ec0a8834900c2005c1cf83f1000203ec3c38c45117622dc4458d27181a25bca2e881d11ca0b1a000c0e700c200ec69f8151002e4d1c772819507e24d7c0d38ec7002600045458b231b8e29ba000c0e700764d1c0af81a700263b1c0a880ff1dca06549af8061002e0fc42ba87a3005234fc000809b022a29744168f3e822b00ec0a8815f00ae03fc0739347034e390c049815505423b940ca80fb00263b1c3c6935f00c2005c1f885750f4600a469f839f1d02266c5368669038e03a42ca84a311f212bc08a8f31019206a4187888d110e2ecc44f88ef18660e4c3a48274838f19a41cf83f119da24f44498193193a240478985710c0d000601d815101f6039c9af8061002e0fc469f8787104e172460289a1038e35f4740888f12ee0004057819314da222c880856f0c0d069e07393470076054407f815f1dca0654030801707e21e8c01480fb0fb2026c8d785c900263ac43c285a4832b00ec0a8934714c6039c53f8ad702be2b4c33f86cb01363ac456888410745057e07f815f034e2b2a0afd34701fe1e8c014810b025b00ec0a88061002e0fc407380fb00a6172457e8a830f0a299a07fc06100ae039c00b9347024500ee073805700c2005c07f901d0246069c01d40ff807615d402b80ff007603ec4f38fa5002608b408391570e8e166c1db403b825a00ec4f38af88077057c0ca87d50dc616442c9842b0fae12f425d810124f2419c4ab803b0f163a120cac15f025a20d4231826f045a1bfa0afc05713ce118c458837304de065437f412d825a1a54260815f044208b61b880f916e6366423587908443057c1b88057020e065457e87471162263457b415f825a13040af412d844208b404d812d062240742df431182be09be02b84630d6613645b9422da1ce1e640d0422181ce018456f901d235a1e643d08e1c835f141c0da41a180c2005c0bdc05701ce048a09fc0bd2665039e073813f093e09ba09fc1af01ce0dfc70088090342368c07d805700c2005c7818029027e014c2b4809b0fb2041c30b8e7702f504fe1bf80e71c0206846fa801281cf4c140d78221027e3c0c0d0801300ae018400b80e7297e03fc37e40e7835e088435e813f0342022c00980fb00ae03fc0a8859b01cd088637a801301f60684110813f80ae281c4ff822d027d0a763d1802883431e840d0426f81c60dfc3c98057140e018426e8b99063a3f6c2c6425d8ffe166c8ab82538cd22b92116cd830f723ca20d0c057034220220d7c1af10fa529c11641b5836a171c2db422d802606bc07d8061002e2044404939b2936279c3ec8151020e2e144c2898311ee23fc11087a70052094c2e2822c84a72b2c56f89a514cd08b630b85690b3608d473b87cd1d3e2b94095888084434d846fa41afa7364c1437789ff0dce026c0298057140e377c00941a780a6042a0d0c79b0fe5065602b90e7226905b605e898281f703ec0b68057159e018400b949b21ce360c7d28b171e062bd43ec8b150052041c3348569133235c44c288f105f64ad40bdccc502a103ee0b6879900ae03ec0308bc481f7015c0b6801306fe03ec4418b150e363d0a0bcc8bb130a3b5421f8c7305fa1c4a07dc16d01f61f6440440fb80ae05b40bc80fb15c62c5c5358013159e018400b81070e8e35c44c2844d260905e602b806102da004c58b88090fb2331491f416d80ae2b3c04d819502f205ec45c8b17034205441b9888302d906865358061002e3e9c58d419580ae026c7d2816c82f7015c04d805315ea1a540308179112647f41b9817b13fe1aca0bdc0571c0205b20bcc05700a62bd40308017017a2a1c42a816d93262c520afc15f00ae03fa0afc9ff00ae1aca0acc9ff00ae2cc40ac815f02da05ec545416d94de2b4c0308017073e0d548b4921482bf015c5988b1726c6018400b88b9117a35ec9f9808b02be2a2c05e879b0135057e0ac8057293105665988a6f15a6018400b87870d56056416388350dfe057c45d888b260a248a0afc061002e31149828a8a82b329bc5698151069e018400b8b3100ae05646d28a8b10da1bfc982415980c2005c17d8fb6825b015c458412180a6015c030801715962bd45338f031c5e31644bb8d271b6203fc0a8405782420444029805715fa3e946ef41218222014c02b8061002e2b2c533812115061f7c08385a71172369457e412180ae04443d7812101dd015e02b822d00ae04b403087df02b2097444486ef02a2370469f834701de12dc6558741032904b663a80ee80af03bc08887af00c204b402b815f274a004c2d2834f02a22f346ce80e31fb60a74426858c82bf04443d787df020e04b40af8975274a018400b8013074a0fdc2d2872d05b62c8c21c92d91dad057e0098061002e015c1b3815105f604b408887af0fbe041c7db93a51f4e169202bc12d00ae04420acc1110f5e094c7d5412d82221f7c0838d191aea094c1f2846481231e840488799013649dc7d290de81231e84048810b8f32026a048c9f7021619f40098091126242dc4628ad48123004c0308017017a438c38e80908217018400b83a51d02004a061d47b034d024642a8b2480c306bc61a809126ae0182048c10b018606ba030c09102163e943d5806102a21e1c68c80fb0136)) (q (ReplayFast.packedGroup 6 0x4290403d800200f200ec0010039015600080548113000404442af800246ea13ac001244509be00093ba84bb00049dc425380020aba121c0011fdd08b6000922c844300048b34217800231720eec00120b1071e000918e834f000490841a1800245ea0cac001221906460008cf282ff000475e417b800224a20afc00114e905660008b1c82ab00044e7415180022b620a6c0010fe904c60008b3a825b0004555412180022d0208ac0010fd904460008b4682170004576410780022bfa07fc001152103ee000870081df000459940e780022ca2063c0010e0502860008b4c813707748fb4091908638ca045c001168e2b1459593d714ed00ee01d8f2880c316745654057800243b2029c0d5018d00ee5ae851b055a3e8481083cb1fb500660008add15a62b5c54c8ad9274a32345a8921b18c61d0c8a240178f3e2d2a009cb21058e1e2489786c1029a2cda000c001002e004c683837900ae130464f879301c631c4a1989ff04a2407c48840138002005ca25808b002600ec00b800100c2028404d805313662bd404887e1020e4c1499c86bd0dce299c7818af9090600a4a438747003226144c187331a4607dc07f40919012005e0308017022203bc02987df00021fac0488c532359005e048800100c2005c08580fb0122526c077809b00a6039c085c0ef0122000403080170f46308408581510f32026c5d880531506299c1a5808b0d060b5a085c0010fc202441b68f490f4227dc08540ef80ae1304030801701de045404d90e708cd045608a8ee30122018400b8057098203bc3d781230dde53b208ac0910002018400b86e7088e04543f08995024504565f1809181221e9c048800121fa0e142f940e780c246b2048c94f012102b607c8b731b32151420e833e8123024431e80ad020e00a40008061002e05442be809b29963e44786409181ce00043c3803b15ea2c5c08a82c701222fb40a841158f7a000403080170afa3f0409186f50c21039e029809b014315f400040578002018400b805701422b7c029809b02221e745758029297e02b4083948501ce2a0408a8ae70e8e048c68e8c5104a5045603080170142039c02b8adf00a6044404d80ad000203ee9c5812281cf000402b80a115be014ca25809a815b231400040a180ae02840568799011502b600082ef014324cc02b8001015a018400b808b0142512c0988122815b00044e8808b8136014c6f540578002015c0458d93268e02b400083391f56041c073800100c2136c00b40e78002018499a8016815b018400b87af21ce0444091408b80021f843c686bd1d0e3b1c6f78fb317da05443d0808b21de02b45398b2707462a3a056c0010fc237bc76387a1075200045f681511f66018469f87e11d8e3a1c6c683470f4243bc6d1808b0f1a1af400b8d1303fa24c449b8c4311320cc4074859509a216142e1879913c6026a02bc0570f422ba4575879908e5015e4d78001020e00ec571805706f2512c575879301361af40568ae729421d1c98a8a6501ce1f044c289831a4607dc39980fb005203fe2e488ff1886018400b87351062043c60284ad0b6a0e34789850681f700041bc908a81cf184c30b8925005102b6000810700ae00eca25809b15d6194c75940578076000454080570fce02b43c98061002e1ff402e40ad80c2005c540800100ae1f9c04d80bd1306224c21a834728ba3b9a02bc061002e2a0401d80010f220e0c02e403b887a0006073805700c2005c01d8001024500ee7d2803a800302b407f869500020484085403b81fe1a540008115007603ec37f90c281f700ec09681148077018400b80ad01fe1a54781803b02a2039c07d805701362ec40298827282e481c5418acb12ee25f41a4888f1a4e2034737844a825b1f646c1411580c2005c05680ff0d2a3c0c014803b02a200040738d3f01f6015c08381230c2e004c5df8747130a260c7c7892b1a4e348c4508f130d7a097435188f10d4252fca5e8bc9296e12a4600854281ff02b400080fb26d602b4073949b03421e8c014902d0dce220c861824301361d84096916e815b02b407f8ad3293602b408a81550ab2026a0aac115015a03fc5698ad70fb22f8c3d09190822b039c0568a7f00c2005c040810681ff02b40738a7f0076054402b8061002e1a54048867f0136439c09140ad8076054402b80ad012203fc87387f31b0503fe030801700760544056809102f502b600080ff015a3e940ac40ad822a03fc33e800100ae2f8c373847d20ae12ec0aa8029015a026c873868901b627fc2c186570c0a4efc45a40ad80c2005c01d815106920e7c1f880e71a7e03ec05e85c91afa224c45c888f198202b400981911a360b640d6828503ae0cac42b883d0ef1055602b87a3227d045607f800101ce2a3c5408a8b17c6526c52e811501f6018400b879b0fb2022c4d28106822b039c373847d20ae12ec0bf8be300ae026c3f980510cb6024c9c890232036438a07fc0ff01ce2a24547872d01361e6c07390da81ff00040738061007634fc0a88017073e0d2407f8013022a0564536815f061e03240aa415f8076054403080170f0e221c6068b8928ba0b1c3d083a682ab000401d81510f0e50cc2c4849d0976398c2c880e90c264a5c1638799042e026a08ac0fb007605441a48061002e0e7c1f885750002039c69f878721ce026c05e88b91f7a) (ReplayFast.packedGroup 6 0x3e2c6768c8901921e7c2ac8089059e0e7c8b58da507220a9418a8177016e099c13d8284836b063c0008057022206be2fd905310d1054e0c7800100ae3964088405396ba12445ae8f290a36169419b815303ca014a0bdcc3b09b1003e6ba817a8003000418082c6800318040738001001e05ee08381590b3623840854113891637840cf8112826f084ca3c4125873a0e7c98780fe817704442ec82ae80e704c40778607020d003e09881250002041c30480ef02f6162c2ac40018c121e7c0988159059e04840a185590c2e000475a871f0e4202ec38781ae800318040738131000201cc25380ef028604843908585093211dc16785590112056430b8d7502160554007856f0cee13cc26e815f00ca10bc6778071130a260c09b846d11fe02ec21684a5036a099409481f089bb05646ba810b02aa13cc33b856f001e185c2aa87210f8223744c2898308da23fc25281b51d3e04a40f8842c835f055447f81af0175129e2ac8073059e000430080e7026205643a887bd1c16260c2c3858501b63ca407084990d0e048c03884dd0242097c05d4073859e180407381310cae293c07f807301de10bc027815e885f1bac5e340738b1a10bc0398982885f382c0ac40738ea219c40ac858d0c2e195c14085c3024224e447f81550e3e02ec38785b280031804073813102aa054402b8111085e03bc0008539130a260c6938d23114205ec2ac879f059e0fdc25385c3149e195c07f8281073e184403944a7894e219c08544a78ce2055406d8f290d7a03fc3508cf50bb6128c253854316e604b2217c05702221804073812502621e7c2fa80ff02a205640aa82cf073e10bc2e186570b1a0a0430b85eb0c231c7c090442f8f7a15642178610835f099c0d7442f8b0e2dcc6cc80f90996036425e8dd1085e1652308c55902f6054416785f501fe0e7c1fb8159025a0d2c6d5880b130607cc450839104be161c265858501b644ec06c45f581c6293c2c345399b4238241fe817e8603015c2fa41258c02039c18081070c2204943ae80ff05ea1852092c611064618040738301020e14e40a8878302b204c40aa82c702fe2dcc3ae8d990a8a03fc1b782f502be0b3c2a4879f0222172409246118c1a00f2180c60101ce0c0430887a5007918460ac85750c4a184407f46258c4a17d63cc811086030b1c31a85390f0204c402b812102221c7c18085f48c6b04c439081208c630fdc2fa46258f061e0430cd3210c2b1e94167461186ca0aaa216c721085914e630080e70c1a182401e82cf05ea03fc117c36b07b204cc17893eb03ca08bc24785388c1b1e7c304c0570221181e0ac86170b1715a475b455d8b16157400d46058586057a2e2c59b021510c6a3082c5086236fc52b430182a21e0c0ac815502f6156444e85c50602260a300c67d031d17de07f812d069634222fac79f059d16ce38b85b304ce15bc0d745f391fe228474f8127279117b62d68e7a8bd70fdc0398983118101ce17a88a111fe0e448b5807304ce15bc283430191fe0c0427985b2860323fc48082350602141a19dc5bf1f5e0cec16286388677518419d8592885316fc1ca946087eb4f4c53986e515d50e5621487670faa1a72141c59b020d063e09881210e36039a0bbc3f502520e541c9843908760a0c13387830606063c0b481770b75176e33887531805172e0868a8a8b8f069446d45bf8f321ad454945b78ad22f7c4e4434f96aa04b41a7815e8b531e7c16782f50f320b1c0648151060e0e7c6cc836f02be06441878c9d1172369409045a7843222fa285c50b0ef90b167d782c528c10fce734834b041e0bb2171c3f305c514e6011853880070bdc00140f1882603c2125d3b1049516962d4860c8b2b16a431d401f8b52007a09ac5a9026900a62fb80288b1b17d4014458b8c6a00a22bec625005115ce2f680288acf17ac014455d8c6200a227ec4fd005115663ce80288a931eac014453d8f4e00a213ec02d04f9108619284208a730d944bf40bb8f3a02ea033c3fd00cd000e00186b088330d3420c41f9881607e2078c36b01e100362e7800c8a4747d409044e589ca3bfa290c06d17e5147e29c85668a2b4fbc08844f5a58e039a278d27f025913be1d38a1089bb01bc42f44db8056247a060c50d018113661b289f284974fa412544d1805a15ca046c6f7011912a60178662893f450c08844838de241821a4c3491a6111e601687dc88eb1bdc9964415882a4ed2239c919024111ae3018c84816b0a3c05a43eb87d60b1a102c2050259119e9ed815888c74f740ac444d8cba0b3a225d3b70221111e9668130887b254c085442ba36e039a047c08f020d105e896813087d3473c16743e5a2ba0b1a1e8ced102610f2e8ea82ce876f48a416343b19eea05621d4d00b02210e9e72382c6874739540af439796a6041a1c2cb5b01fd0a4e149815e86f3122c4154299809a0a62176c37906ae0bb41c1d45f15910dbe7f886c506dd0bb6734884306950a66378821318f60a641768dda86ff1bdc7d5420f9b3212e4107836e86f32a1c734834b10862f721b9ca9302220d5c56d436f81f20dbc1a043718d8e1a8a1b4c1b317a5014e8118052867b0cf41b08369024501a650c806913050006000900086db000448143678002105a1a5c001279d0ce6000880486570004501431180020e5a05dc00101750bbe00087f685af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x841a6808f068e167c21e81a51c7637dc7a9815b01563eaa061c34b00420d340618a87034a0ce43d7808f068e167c21e8df71c763d4c7d5837f043702ac0adc04d1bf2073c08e801b1ea6056ca0941cf81ee37e20d4c7692761045e035922a8157013437b855f1c76397471a408d8dd611f2010caa9025a008421e91b906960694010808d11b62aba046c08d01561f0c3a08747022e2a920d1c6eb29c642a41068f08822f073c19c93b1043502ae0558aad14f6260c05e8a970e3a1ea41b340ab825a0d2c0d28021087a073c3f4859f153a17ec2c288ed0cce1264841408d86720d2c1a383ef022e02ac0d287e9034611642ff82e70119045e010843d025a46e455683ef022e04b41a581a5039e008421e8a7b06720d1c2cf8a9d11b62edc1f2806f24c20f4c54b842f017a260c9184117825a0d2c0d28aad07de008421e81cf0cfa29ec19c8225068e184c0ba859f153a236c1f28bb7050201bc0f49261073a0f4c14b8d3f152e2dac203871d06ce495412285c30ace160c5f2861f022e25dc4b88085036e408c445889f10ba21ec41c81a903ae08c490942458cbe158c29b83170e31088e1e283c70a81086e25c8c16839f0d2c05581cf06724804109c7e9255e0ba4a1d42098c3a186c3df877d051a371440982e2839f4804010843d025a0d2c27181cf298646e20e7c021087a04b41a5859f0b422a745508585034a1fa486540ab81562a820c7c5a1025902ae09680210b4210f2046c4b90cc10086046812d00422a8419c834b015610ac37b8b5f018502ae550812d0cfa4804271859d08d62a72046c12d00422a841a580ab033e0e1c19c804d069611d437b808d00e213a428c8867018502ae1c3818f067201341a583470dee0234a098df9015642c20c7c12d00422a8419c834b0ab6030a0bbc71b06cd0356396842a81871674047402181aa157c0108339009a0d2c43781a5068e05dc07b801b05ce030a0bbc33906960d1c01080d50ac2068c2af804d10de42c41049201031e408a06ac021067201341a5886f034a0d1c06a817705ce082422c90230fd248040c7c4af06f105de25c804d034a047415d866502ba1fa408682232402524c7be40d5809a069408e80c305d205dc90086f703de139c12c84e900e2077c23780d482ef1fa42bf86668187096c22c86f70fd24802010c347067201341a581a5023a21bc0c28177031e139c27080210dee189c25c9201010e0b9c3f490cb0185063e19c834b068e15842af801b05ce021c061c25b04aa1bdc0e792010fd2030a010c04d0576139c270815d0b061bdc010898e82ef0ce40268347069606944378185095e12cc2c790230036021c173909504b6077c26a92010fd21992094c6cb0d8e057a06ec30506b20a4a044cb3902d62afa023cf47168901060888b3516860dcc63f4001800201040c7805702220224083879f059e04a43cc82c7028617ec090807b191228bc00d85850996086c24c886902a2037407f8047103e057a023d3e9008e011206ec0dd1772277c135854082533964085879f059e1e6416381310bf6048407786c90b0a12644348151024b0fdc7678512811300040208445031e015c088804100021e640928129011205dc5a7860b097e334407d80230d22093c126824503d21e7c1a1827f02020b2c00d4177969e4f2a044c4a30f3204c425b80ef058e3be40a880890c62144a092c0010082015c08887990262063c023812516e5054e35d84f919fe41aca35412996e60102092c799083a054412182cf07de0b1c09084a3025212dc25780ef0a26368435e86cb0ef626144c5815f1a46203460d81250d5249e421c81f3247504a607c857507de107412182cf0f32048416384a302164d6c07793e9097604a40a9815113fe05dc24d806d04261abc7d780ff07c616a42c98ecb0f75084e5eb8d9882ef042c090815f05b6128c9ad80ef0d221a240e286af06820d1c0bb839f06ca03fa0bbc4391176222c6cf8faf01fd04a6090815102be0b6c037849b0251054e090815102be0b6c2bf8b7702531a440e281ed01fe0e7c0c893ac824f152416740418c1a04a4000818f00ae04444a882cf025a04a40c7800100ae04443cc82c7080a054c08385590ad21fa409881210e3e1c8401e815501fe084c4438177067209940208309024e23c47c9867909b50996167812d00ae04443cc82c702a61564090803d026203bc1b689831ed1010621786eb0afe1a2c3dd81c50081084e44f92bf0cee19e4386869682ef101438f87211f1a10b40bb839d0f76170c10989851ed1084e2b48f9311e219e4386870b0a0e22920bbc569061e03340938f9302ee23c2093c8a3130a049a094c03d059e054c083812d026205540a883f1025203fc1a5839f031e015c090867d02221c8438f8799058e050c7758973130a222c7c98f8d079e183a094c213031d049e1c983910252049c3848265014e1f2c30f81f0842704b4167815107e200f40a980010c7a04c402b812102221c7c3cc82c71dd626144c1898b1a4e203410990bb01de0db42ac4213825a0b3c0a883f1007a05540af834f05b64dc44b68ed5087e0e844278d86836b15f42c941778cf208f20a9c00100ae04442fd8f29031e06d402b8111000204c43cc82c7024208b47758985111604b40a88d27131620344c188ff1142348c33e81530216055407f834b05e6) (ReplayFast.packedGroup 6 0x4b4a0f888681b31e6406d85fb191228bc2c28b73088a11bc00d80d9042a317c1608257176e078c0e1425781b603e42fd858516e611bc51784450036322406c821506820d1c62f84231b320dbc064801304ea0684138825684eb3344063938c84e32fa42c980a10c261e246078d6084af2a5456e83b7165a52cc1388ac681b71e643cd80010bf6161c06d80c904ad036e0a1879b0bf6161c064801300421e7c69f80db152a2b745788b45158e1b7c96440db8bf61e7c6e080130b0a161c064802104ea036c24c86bd1aee2efc931861300f6158c9bf859284eb34fc010826f21b645343c4854f12be0e7c7168c0d1dd62b52138c3eb2591095e00988670042420486d879f1a7e37048a68257130a222c640830f073e38b45b48ad084af483c12ac9b124c5004e0098257132d093e59083f7157107865a283f7158105369068ac080271e6c3cc824f028609543d780e31b3a32241568f81029a0714794858d0cae07842c48477091209d48118be9201a09c413c8b2d002e130c5c5801284f340346d18c2f197e44ca13ac79f1b8105360a6868083bf077c17742738f0616e2127c7991e52293c32b858d0bf6050c12a80e31b3a093c024879f04e61e246e0895f181a30bc715427396422b3c58a8aa114d62ae43b68e1084e32c845678fc904cf500c550414f8c2e053a132cab91ef235c212dc89d1f2a1f0212cc5170a3d095612a82578c063ca212ac255132e367212ad021048d093e1ef8818849b0e0c0a84247869e2d5c0a842458c2e3c1a106c2bd01a5077e6178558822f062c484408f87860e6c00f854880e74504088406d817a3d9a010c06d01fe0ce41a5834703be01cc0888021058e0a7408b808f0ad200e40ac810d0c3203bc33881cf8f4204c20aec199039d00e60d28e3b02ba00e208bc1df0672514c08b402180da0084000415d82ba07ba010c06d00e6044419c81df0042045c37b8b5f011e05de2e7853c822f01b40398216804301cc0ef806d00420ce40868111024203fc0778747022d01ce039842b00da04843cd817680e70d2c036833903be07a407f80210f320f9437b8b5f05e61e6c2ac810d00e507be0268b8f1bf107a63f482132986389c2b084e283bf01b403881438f360002038c06d00e203563d0800080e301b4088812106720f9403881df0e82050c3a380ef01aa1bac0f487190f5242f421793a104f107a6344847103d210bc7e941e98b0e10bc32041df80da044407f83e503be260c05e82cf00da049a0efc06d00422e1409c41db9e761f0401387c2831b077c1068256830b12e4a488f0882730b3c093c7a90001045e93387a9059d030e17483c504e64b5203fc87f121a0b7403f80978106188a038c34b00da03fc1f28159067200841a38071012e185c055c53d0001025e090810b02b215540888155012e02ac2ee85c9124204840ac81110186260c05e812681c31d3c47e40c39e7638fc47e87c08157025c3268ca912261d3c3a68c0d0e6a38fc26740979c8a177c46c407182b2044403883bd1c8a051409c8971113e375c16786470c8609d2038c159022204840aa843500e2187439987350aa101c608a8159021604840c68111086a192c38e813100e203bc04b87b304ea25c43a7874d181a38fc1be4097873a0eac22a845b059e107c25e8963048e50b2038c74704ea1f041ce898708b635ec16685cc80db01b41ce833900420d341a5834700e23eac04b808f0b3a167c543843d034a1fa46fb8e3b0f7605747a9409780420d3403880c31f5501c619c8021069a0d2c0c281db00e2025c2ad80e1022d025e010834d012e02ac19c4097812e1e6c1b34097830a076c038833900420d349f6834b0e3a025c54980c3087a023c249859d02ba21a454341db867200841a693ed03b60d9c38e80971526030c21e808f009a1bdc2ce81ef150d076e3cd833900420d340ed80ab811e16742cf8a87087a1bdc05541db80420d3419c818528a6126421e85850b423f4c5434185867200841a685bf00da0e741a5834705d211d40f4843d053e025c1b381db04e6167c04780c316d603642d08185034a2a1a0c2c45b08a20b0421981852072045204bc021069a4fb438e8a930b3e030c047406d80da10ac04b8021069a16fc9f68fcf0f36362a118c4b924e501b604b833900420d342df8a9500da1bac7e8406d80da025c010834d067216fc54a8c65183603647e88d75085e045e21e90430edd025e036833900420d340618097150e168421e94531f55025e03680c3067200841a68a9306960d1c0d28231012e10f44338faa812f0d1c1a5833900420d3403680c31526069411893ed0982091425c8117012d08c62df8a951fa60ba411842458696069439690e308562edc265858700de036413882448463170c7e98c911eda29f41f783c508a1025e1a581a500420d342df8a9500da030c5498347012e170c7e98c91082a29f204bc06d00420d342df8a9501862a4c260834b034a4fb41a3809700de2edc06a40978542025c4cf80710ac60a0420a865f1a7e29f4309857d080a286464885d50ba6260c05388a110e6375c1c882890bd9030e010834d0696030c21e85a1150e06943f485fb0b0a432c43440c3867200841a688250f36436a036c33900420d341a58347011e030c549859f087a167454381a51bee38ec7a9815d00da21a2055c34b0672)) (q (ReplayFast.packedGroup 6 0xa16675868e84ff32749b7890084f70d6c16842798dae4032138c6d714cd09762228b4e8467167c54041859d521442097cd3f00423ef2069c79b00021e6c069818504ae08cc3cf8013025e46b473492ef04ba2b7459f8b3714f22b1c02394b3152a3fdc80c86c705b60e7c2a7896112ce15ac2b680cf193a35ec285842084bb39a48e0924304ba1b1c7f48f0704e2259a097c233025e034c0c2825704eb0bc426c8495112909c63098bb31752350a12ecad3246e29bc931835b181e26e212dcb4515ae2b045398b31238235c41ad8c0f1fd108ce097823301a509562be8d98846703e46cc8cc306dd04be3cd879f1b82061433e80d30026095c12a822504b634fc010823313ae2b745818b45155e2cfc59b8ac7152a19c47768b710ad204ba119c0211a7e47043e189851306222c64088a10f120e5c1c28233191a2b4c5528abd12e6334c1cf8a14846747043e1898315ae2ce45608b310ce208cc2b48e7e84ab3704a24824723821f0c4c28d2719024b3c7f4825484b7034c631818484af1ba405f425594de466460889b8849f46745548a7321c22cc2126cff10846251a121c6f7052906262b08495031108f68e08a9d072e500a10ac2fd0c922e5443841858f3606120f1c20f14c1077e2be8590838b07140ef87650971077e0e284cd190d071625b906b0389070e56089cb15524e7c17d8e6d0385071e25186130b2d070e26b890081b7142c06d41ad86aa07444b08967128a315c103847e831313f428e409f96d2258464e81f100ea21c404f83ce830b004c069879f000242040c28189164e473455d8a8907e60204646810d164506260d684490312071c0ef81c3157d077e38d8188838f1d048e08745096e490c35c81c589722e0a0c4cac10312070e1f9900e830b0614568938f157635c44c28c81035a500c3c48aa306b61b5c5364185830a06b6050810d0655061622481ad0e362afc8e4818512be303412a825a835b2b040c48d71280626145548c811c221b5c5394189a38206b44c28c811c221e240c48a72835b470456089b104b506261a3829908e5061657d8789038e0d8c22340d38f36034a0bec42304861d8c25e8552829f30345c48c73172a0bf44538f8a826f42f4375818482570d446d740db8aae1df206cc32d1202235c7cf8225018d034e00983d10026034c94282c681a71e7c06c80d301b60002092c6eb27d20114164813681b7036c35e83f50dbe2b245598501130a222c34581c503d6334c54040db8e8a036c56485012806261454d8c810f120d6c1ab812a81b7004c76d87452806167c9418a9d130a32043c4835b06ae036c53340d98f3e004c069800101b24a1413787890e8a04942cf8ac928060d6c1ab8a9b0257299436b8a80824b1e2457b8acb1c22500c1ab8a67153a036e36b8a8281b342044af8c0d1dd61c6c8e640d38026170409040a381f61a2202ec3f521764f1a009c79b00021e640094049957a2afc530910b152d004e00980d90092028c53f8add0f3e2ac402e80d3104a2b22069c0a301b2517a051c0db00260364176804905de034c3cd879f28a647040928081248a2af455c86c7014504961c28a8b08ca2a340928a7c81b701246ba80d38026036417680490cfa15d4177879b0f3e036c1fb812b05ea0e7c027814f03be26144c1898b111622844068cd3061e0a2c8b58391100206b40eb80b110ba20ec069414f84ca2c6c5fb8ae28257004c06c87ac81b72ae455f8ac115661d1436f80a3848a1562008c1b10146004418f82db127e1d64285873e815f105c0868a7080931e64024409f87661b52024c04901b20bba024c79f009203640098575015e054407f80e7059e05641fb85590c2e1f144c2888b12de057c4218021013d02be3cf804900260364176855901b604ac5688ab10246053c4c28c810f121b04057414f90862efa095c01301b201243cf855901b606241768575029e26144c1898b11163204450880d17e21e240be82f507ee0e7c669916b256e0c3c1c881ad02560a8c2bd883310e608f478b84ec82fb2aec3b886c114c2043455e414f80260364024879f0ab2036c0be8bbf1d2a1e6c0a7418985da2a2453e862b0246261464087890d82172a0bec2ed162a2ae444e898519022da458d40db85da184c30b8b83256a2b3c58a8ab9150e070c58b86c10cd21e244b088a1120216c48b540af821a2b4a024c0d900923c3c16340498f3e004c06c85590092054408580ff01ce0b3c0ac80af068e00841aa815f05862dcc07c8d9901de128c2a2859511821b0c3348189130a36441a140af802603fc16782f502a20e7c06c81590aea027c5b980f91b3215142ca817d211e032418794c1110d027e30b8151059e0fdc07f839f177e04b406d89851306262c94b8d270be62034057820d1cde0c9a024c0d9049a15d400980d90f3e156402482ed03c6085404f8a811566454446089850586320442c93c50f11027e00980d90f3e156417681e30b420852024c2ed03c6085469f8dc1177e26144c1898b1116349c64088a1101a09343c483cb0b4209740248a8115ca2a6c112809f073e45ac95b830f0af6385483a82de83c70bb430b89bb256a2b3c58a8ab9150e070c0f1839f0f1225844af896b114230344068393256e10ec09585b10942109c73f4215959e2ae426381e3962a1b6457141c3849e2b3a06dc1510bee) (ReplayFast.packedGroup 6 0x372126c3bd188e05242a742338aee14fa117c0bd008f011c3d48aba83932cdc33489d70f12258464b8c43017a0f8439b873900c62b1c053843712020bcc17c8aaf095209344fd8684833f004c33489d314ee47141424143802645ca079c6db03a2208c4b08c97188632741f0873900c61cdc3b980a7095213fa04cc4190132297a06fc57d1705011e0099122802f072411c401382861e6400b80470026433a02ac377033e037c08e401780aa17d400980470f5e433c079801722c503ce009804716420154a298e2a80ab3c6c009c01301e6015411780f300aa17d402380130267001c71940778e8638ca02ac55900aa011c03b81230f3e1132089c8e11c6501de079801300ee013623a86f7009a306c34481130916408a03bc0471c660156009807702664914506804701e62c6c3cd8617046635d424b80551d0508ce023822ba7fa2c6a099c077008e2c6c079945327f901de023807702661e6c1198013024608ac11ec0dd253d08ce7bc8a8707621be406e8d76826701dc010879b026608ae0798047045635d424b91c100aa0912115c3f504560912099c04702662a1a03bc0f3008e1e6ca2980770b5e1be44c28d23046608f437c89851a46168457482c315ce49645b9423da8a61af46f293c684672c6457186df05862dcc92c8b1680ef03cc3cd9453008e00843cf8077130a349c64083cb0466168454d8fcd1a8a1e2407481f30d7a4f1c2c9938128f2024c2ca42339ab22b8a115c745082d072e20e88e88267020411e40f3808e004c07981331636072c1ec8d9d0df5072e009813301e6072c50692448397004c11580f28267004c0e583d901e6367409980471c6600cc74a81bd858a06f47d741cb81e6011c00981cb141a08cc55d41cb81e6011c00981cb046708ac09141cb8f36246c0e580f282bb03e45b9815d0a9a243a0e5ca0d002503ce023801301e62c6c0e5800727f9072e079804716361bec079879b16722a3c023879f25de008455481cb0ab103ce3cf8047002608cc58a8abb0f3603cc4c28c8104a22c5401081230b421e2415680a084a3001c7914233802608cc00380471c66004c1ec90f884671e7c02380211a7e2da44b0895f181a2e24119879b19de185c2ac423395422ae47368213880a002c5c241cb964e2c6c0e580a103d3043413741cb8c2e0bcc33589cb0f123c1c4b0895f0eae3c5c4808c0d171215c471f826503961a4a0d7c555041101de677861700ed056e37884e480ef340c55c4047802601dc5a281e90f361e7c0d78559167e2c0c2b4859f15e2069442988e129662cdc02386c70ce2294c4aa84a312622dcc2c88371155e189c0fe8a790702056a0f4c79b210201de0098077015b0dac056407783d206bc00985590fd21e7c3cd8213034a094469f823304ae28ac04091ad14f615a403b423387d2020411991ac84a309fc009421383d206bc00987e9052a06941c082130cce1984128853b02b71bdc0ad42138026530c109425180260e040d28295035e1fa433386610a4214ec2b18c7721961a441288b8f10dd07a60f480130fd2099c0d2836b16c603e44ff8cc3083a0a6a133cd9900263b8425c41e98f36099c05080130fd2368c8e0827503d20a3401082930f12259c4af8d7b176630340d282971e0e0adc30994c30cc10a5e5538a711a262cba149cb2715522ce45988a7315fa4b04547428d83d20a6213fc37718b507a613a82671b4602840098297004207a43c48961053e0e741e490db1a7e09fc14941e980262bf42cf81e884eb17ec00987e904e9099e3cd826706560a3414c802105461e244af8c0d0f3e453492180811ed229ea15bc7451a0a3bac30983ef0cca115c2a58eee854700841958b2715522ce45398afd151e19ac0e8859f05e62bac25b81df0ad2249a14cc0130fd20ddc0d28c5a851b099c2fd8c890f3e1614064847728b60a348a6924301023e0a146c02106562c9c5548b3914e62a3c33581d10d0a2ebc66642678f360a5c010826705321e7c2ac828d1a7e453414987890b3e15a44b0895f05460ab46068b8914760adc55342ad821a2b92151c96112be2404606947285272bdc4c48292853f084c0094299852e008400987e90bf61e7c146878928e2184c476426784ce0a2e57e859f021a2baa133caa9052e008400987e90bf61e7c56085851912032413388931a8a07cc5f0828a84cf2aa454782f304cd0a5e00983d904250a5600983d91f390a4e57d8fc51dd50a3635e80bf04dd07a60f48aea84eb09d42c2828b84b2389a13ac46b10d1099e64e8e930a4506be0d7801284cb0c7c41f823701d62082009c7990025090e06b831c80c30184162855c847b1e7c55c40d389ae333a030cfaf01f207cc962859880271e6c009402f805e00ac0168f27133d004e00080d30026099c132827b00c2004c069826704ca09ec9ff801301a6099c132827b05160bbc3c4859d1c660bb411e824304e909ee5678b1708c6448413d828d1541099606982ef04ce257c6068265159e18b42ac426592be30344b38bb301a60bbc13391c11ae20994149862d0a9235846998abf157a184c3638d43094603e42cc429396722cc45608e0b0a91099606982ef12be30343cf8264851b0244535426781a6004c7d4828b01a60bbc009828d0b3e16747bc8ae3021a3a541d88266851b2bd42d088e115bd0a2e06980130c65))) (q (q (ReplayFast.packedGroup 6 0x4c59a8807043a218c0df88e3167a454c705832f19e902fe00984b10026000c05f8fab002602843c489610e4602f48d3872d20c5052e360878912be30344b38bb302760ebc728413b8e721b0433488070e6e1cac1ee8de6817f000c0098b350d821e245a5896717662d0c6b7926b12b101d63c4895f181a16ac05383b91ca1000e8168002808f004c4af92bf1295000e0098003210e011c29e80d2808f000c13a804700ea02fc3968b150b42056c57240bf84a61e244b08c43197a1cd4396878912d2245c4af8c0d0e6626fc58a81030b92185c12280e10eea4a9203ac013008e112c58f82450e82469459e80750bde3ab203ac0131209011e13a807504de1e244b080bf017a04ec023414183b61df209dc0030e5a02fe009807504de1e244af8b89181a09d405f813b15b605041fe8bf51b0a312a0a0c01305862ab209dc013000601d4137878901fa02fc4af82bf155a19ec10f40fd8026437205fc0131656000c07e915880eb01d437880be80eb000c13a808100ea1cb402341178f52034a03ac0130006094c3c4895f181a258464e8bcb04ea1a544e98b2b14ee045c5ca82fd043a07c443180750f060bcc0d6411780262cac00182530f12258413a871b167a471464e80810026274c39781bb05e6071455640f5817a152456340d38026437a067cacf15420ff428140b3981a0ff45fa87c318e605cc190409987fa03d2045c0131d59000e001826701e501fe2a48ac0800701fc3c481e9000501fe079827512c202f461a8ac080e32b240028a9a80072c9c13a8003074e004c5a58a790e462cfc0dc802f8f522b1a001c27500e215d404c807f06561cdc39c86950f1225844af896b1902325c6218c9d11fe02f4606880d197a00bc0c18103014e2214427884500060ed42818c9b05fa0ffc2e482370c3e3c1c296808b032e3dea045c1d11a1e0c3435f87830b75000e39c87370f1225846218cbd03062214432895f171230344b38c57193a298c0018419030901fe009809904ea01c42ba89d3075229dc8e28adb0f12022c4b0895f12d20e2464b8c9d11fe303448b82fd0276033c08b80b30326034c30b807e8277016c286850f0a121a14793877f0cde19b40b785b9109202c413140cf80261c9ca1a40b380261e244af8c0d05fa25ac406896111fe327464b89d3019e045c1d989c11a1e0c3434280b3027605043c182f704e610ec2da846107fe187c401411780260bf44e985f1014e13dc4bd82b2819f004c4e980d3019d026613a869500e215d421a832b0f12052c4b0896712be325c64e8c57181a2e2401780f313ee02f404c8117030b1ce43c48961188632f439b8183110a0b84087886502061c8c4af8b89181a259c62b8c9d03a2000c11c8031101e07d43d88237095a187c25a414b864610d413a869500e215d43c4896112ce257c64b8c43193a315c606802f01e632f44fb87390e6e02f40c18865110a045c001c1d1054e0b8411c8003040d045e3d48a6081e7004c5a140d38292052c18a40cf822e17a204fc4051cda061203fd4570b421202038c013042e004c6f58071002628fa038c0131bd6004c038807f137e2cac5448b2715a244641f9809f01422c8c62387890bc2173c2f1896112ce257c640829d06be310c6bd8bb3181a140c00292d917d61cd4052c52b0206201c650944310c219d44ae8202813f2c9c04f832b0dbe0ab204fc01316561e24117896080ff01c431e807f0142027c14e85bf07e61e244b08c43019e074c05240cf80260a742b48b43166a2b6c3348ff51295027e00980a11f560fcc3c4896112ce257c6408c971766303466f809f0e5a1ce456b8b4516621cdc33488070a69027e00980a11f560fcc3c48961192e337c4af8c0d12ce2ecc1f08d6f16862d2c59a80d3008243443e1866917d6201c1fe84010a66027c10a8225033d01fe038807f0b7e03cc009859f03b22bba03fc07100fe033c079c0f303d20caa079c3f30f122584621872d15ae17040e980de819f004c038807f07e6274c2258b4316962b6c3c4896112be32746068b890e622e540678aad19ca0bcc4078c731de6256a067c01316861c6c59e8013038a45ca03fc013208d01c600984b100fe27bc009807f019e09d4079825100e101fe00980cf014209d421a863d098207243c480f312c2259c4af89bf16562c9c5968b23188635ec5d98c0d017a018c39a873325b2323408187c102ea22bc06d840f090e009c98b86a70efa19240fe807e81b7020c6e280da839309d4010815d01b903ce00980a1086a1e244b08c9719be034c05e91a7141a48040e4878912c2310c031873912be2e2460689671766203c08c80a881a7004c050878912c2325c66f895f181a259c5d98c9d1ade2d0c5a58b3521a21f0c65b87c10cd23dbc0ba852f11be034c7c6873a819f033c4f780cf02861cb42e040cf802609d426080f3019e2cac5938b2d04162a8c9c3826104fe1e24156832a84ff004c59589bf12be30345c487350e663cec4078103262e03843e0861f01bd082e2608695206903ce010848301b9033e13a80df0ad209fc067872d13960a2c0798a72819f004c26089d308962d0c5a58aad0f120bcc086896112ce257c4778a77238a020464e8c57129a1cbc10580cf078109fe00981c521bd09d60098faa84cf14f44fb4261877a178c067826084cb0fcc01082519932) (ReplayFast.packedGroup 6 0x1220b5c7350e66018c081409782ea22bc4868097081d012602480410b7e2a5438e8a8d070a1e244cf8a7d09be14f2024c04100be10d40b5820912c2259c4af8c43193a02f46bd8c57176630345c4873517e22af453081e3197a1ccc08181cd1a7e2a5c02481fd171a1e847b98ac702e219240fc8236839b1ccc08188af0c7a10d419181cd03f71b1c3a38c8d1e0e188420785d703f6036c29384c90d4d078e0f1820993722dc453741e3853a258405e8ac70a7a0b820b5c0bf0082017c112816b03c62af405e89610f124f040f7d4530209078e69f84350d8e2dc4399824d12c2259c4af8c9d017a35ec606873517e22a5c0e681418d8e1d1c79d814082d702fc020805f02d62af405e89610f1217949e041cd958e02263d0871d011105ae5b88961017a08940f14105870206940824041951e0104164816b02e71e945a2416b96622a3c02080dd1fd2257c606896717660b241c48a73086a0c4c831404180be01041328a8e8083017c05f81a502d60104a2988db1689010602f80bf19320e040d28a8f166205aca298bb7278e010403782e90f122b041e9845112be0fbc60680c324c505ae1c081a50b82041637b821b03dd017e02f81db02d607c408280dd03a23fa40b981ad12ce2ecc07981c7a16e1e840fa417383b603740d681d11fd2259c5d980f305e6257c5c481fd066203a409482b3055a3c1c0e386a680bf041421a816b067205cc3de829d0b7e08244dd8b171636118c5508a6b1fc63fa439981cd05e62e340dc896112ce257c1268f131af6315c5d98b890306017c19888b311aa05c403c84110d4e020c70a8527095608fe264877c841310d4082816b02e616fc104823f14de1b840dc82cd8f4a2af211fc10502d60ce421a81730b7e0a742e482090252311c1d583bd0e6a1ccc3de87a506723fa44af8b8912ce2ecc6bd8961025234fc54b89a714c23c4c0c1805f03fa2e3445988d5066205c403c84110d4e020c70a85cd095508260b987a5059105ce19c8123056605cc54389bb13322c5c58d8463154229ac7f18f071fd2323417981cd12ce102c1268bb30d4e1ccc2214173867205cc7e8838515162a3c78390fb191a259c104895e82e70ce40b9823f154a29bc17989b90dc207e4126895f039a303471f8c6b213d08fe19c81291fd21d1c646896712be3c1c104cd7b1766303430d861d0e8e168432285d70412087439d81fd11a607020b9c33916622aa45398fe90d9e0bcc0fe8b8d12ce257c0e6840d0816315c5d98c0d288608742b2881502e608fa0b5c09502d50b265988ac114e61b3c0dc416b820a048c11e8a0d0566041492292fb20623232082c0ad004202fc08281c90b3a16840ec9453037d0416082816b16361c747da416b820a02b40b58021017e167422794530e3a1ea420b416b815a008405f859d0b420b22082c1050b7e02b401082cd162e2ae40b58b1a859b008414e85c90b7e02fc2ce85a105920c9ca2982cd1ace2be2193d3c709a62aca164caeb28a62bf2082c0ad0042089421a82b3020a0ab40e481d101e61b1c64682c90f1104160568105056600841958327150d0cae21a80ad020a045415980210702089419589bb13322c5c58d8463154232343c482f308160fbc4b3895f049a35ec6068735028214143e9850a8283040c2fe8140865702b408282b300420c9e05f8225086a16742d0844f28a64f1c5738aeb0f121d1c64682c992ce257c7838d7b181a191410441058566008408282c9042a0c860e8831d991a03ca082c021151629ec547810514f90b2615982c913322ae40368aa085930acc01080bf0b3a168418e945305922aca18ed2cb089a385c03643178b42072218ac2c31cd1005625784b3083a005208ccc43106238f408c431198862724166430f8b922bd2186c1d90b3a0722166c2cd15050c263d48a8c82030404212833e860301d411b850d0a12211c6e64041817a25843c486cd00810be62cf81d885e302f44c1889305ea10140368e6d1c821e52171c8f31b02257c4b585e1181a20347998da10f9d0b864b0896712be02f45d98c0d157a29841898abe85bf050c0ec42dd8a920f2a16bc5cf0a9108ce119806685a316747d48091150607644d98af9076a2a741fe87110c7e0d7434d8c46859b076405e8ab4859716740ec42c9817a25843c484670b422bc4573804180822a6a098c7a902610b0605f8216808302f4449806d0d363512009c013008102ee00980ba80e7004c03940538026014a15dc01306e50ade00991548033004c00c42b380260b5a157c01323490ab60098d6e854f004c6dc42a380261e5a14fc01319c90a6e0098e8c8533004c15742978026528214ac01328310a4e0098f00851b004c92b42858026145213fc01321c909ce009844a84a7004c8ac4251802637aa122c01322a508e6009849e842f004c10b422f802648e20eec01303b9087e0099182842b004c8e9420b8026472a103c01322e9065600981948407004c5b242018026274a0fac01316790456009811483e3004c5564111802604420f4c01315b5076e0098a9283b3004c58041d180262cd20e4c013163d07160098b4a837f004c57741bb80262caa0d6c01314ed067e0098ac482cf059c46640bf802602fc5958a8900062c8c5938b7112c202f455d871d0f522c920c9c013129506167208201062105ce2d0804a82b7)) (q (ReplayFast.packedGroup 6 0x484163874702b203fc088843500720b3c0d080bd009e514c4a4898302161f043e186c9035d04c600180d480bf000c088805f02470484082c71d039d037e06f811081eb000c10b40df8e5a039a046c5730311017e001806900060b0402f80ff00ca04b416381110186006e00d82ce80d3049c0d0405f80060b1c09080ef0e8e03fc0888039059e02f4036898302fe1f0201cc003024d006e090871d0261000e001805f007218a45c187e30c5201ec2c8819d00362f0c91a401f958202f44b087890d7a066c1fa4003811a01a400f81d90072000c041c8e10285007e03480f3010606b44dc895f038a04140f882070072000c02f801f0245020e034803900be000c12b81bf05f201a4079803900be000c12b81bf0dbe1e244af81c500ca07c433d819f01061522062c4091bcd01a6034808d868e008401c805f00f6072a03fc2f30f1209344b0895f193a30345c48735005a037a034c07f0072000c02f808d11c201a44cf8a9515021b7c3c484df14fa020c95840698072017c00188e1011a01fc082806915e21b7c3c48961017a2b1c92f808380f6007c20f808280d300e400188e1018a01a41fa878912c2257c6218c9d181a2e2439a8cbd005a4fec06fcf3b101e0372034c10d01be01a407a844f02e21b7c086871d0f522ba20b8c5cf0ad21e245e5896112be23d46218c0d17121f340b5817081eb0bcc07a8ab30b9e098436f817480d301b403487410c26068a0bac7890e662f2c623895f07560eec6068b89134e040c0b8cf3b101e08da07ac9b3156a2b7c26f8d5881bf04349fd40c580be00e40018d7500f62edc11882810542031400f83f501022a5c69f89a70f1209344af80dd181a2e2473640c585ca0e0437582112799023602f81050072000c06f81df036a12ec25e9023046203141fa8789011a2a5452e8a7b0eda152453e408d80be00e406f800303be12ec0da9023097a08c406283f50f12258407a805f0072000c0ef84bb036a408c25e8231018a02040d280df011a15241f440c587021bac173818c811b15f42b3858504b2197a03fc10515522d1403f80390006017c04692ef003e024e47085c0803f06946ba807b176e088c4ff841f046201ac13680930736007c09a80c51ba9023602f8aa9151e00e40018381021a02342e081a5176e030c1188415158101fe547805f0c7a0bc403f41058072000c02f807980ca3a546a0405f807201e4010805f0392041404541238cf615240cf4105800607246ba82ca81a741540698741238d01e602f81c900f2022a02fc03902460084001810500be16fc0a0c05103520fd41d181b90f4a0f2a091c09500bd041601c80790042238400140799d2a00e202fc05f024601e411e802080f301e45438039000623845ee40d3896e1ba467e82290b3101e601c800300be048c15980790f1205041fa40798072000c4b0895f188632746068b8901a600b447083f504561cd403c8f3b101e179c08280dd1269034e01c8a0d1d2a0f2a02fc03900be0d1c01082bf1782034a02fc03900be2a1c0868bdc828335d408941058e6a3914057cc6b099d017e01c800300ca0894159810d00be1e2411586df1536030c1e587a90e3a02ba061c2f3017a3d6a02fc039021a000c032896112be310c64e80bd181a2e24016805f0e6a030c36f8ae3153631ac7228e3f0832133a061c735005a043403c880f0832179c06180dd9796133a061c10d05b901e6550818f1535017e01c810d0455010631487a117520a3201cc05f0f4a017c02080f303b600e406e820912be2e244b38bb3035a074436382ad038a3c1c3098a0d03e207f470d8f7280bf010407981db007203741048967176606b40e8805f040e00fc0e381f0807300e43d28041038a01e401c80f303a2017c64c8021191a0fbc0f781bf05f2020e111814080f301040ed805f04ca02fa01cc041033e017c0d2804101e6074464c802103e202fc5b8895f181a3d7c0e287e31f720e04a2980388083017c02080210093083c5b180f913fe330c20e8ef8808301e402080490e3a0c22016c02b005a168a03cc0490082078c0e687a500f22a9459b808320be017c02081cd00f2078c55280490f4a2cdc04193c103de02fa041c2f30f121ccc5e5824d12be30345c487351e76203c4ee407980be01243d281cd03c60e24020863d086a1b1c5b8873312c2259c4af8c431af6315c5d98b890e6a32f4061810514f23a6c4eb8aaf03fa040c179832d115e23440b8841100f2020c70a85270d4e08fc0e0410596e225846218cbd0e6a257c6068c9d0d8e1ccc3a38bcb0f82188408282f307b62fbc3fc410596e2257c60689671766315c6bd89a314be040c06dc8af03f5030e5b88961188632f439a895f1712327439987a5017e030c06d81052509036e11194530aea089433e81a50282236c1f789d7155e060c0c582f310ba20e4196820d03fe075c66640c3844a2dc44b08c43197a1cd44af8c0d12ce35ec3638733071218f421a871d0e8e32345e587c10c2618840ba89a3154e1cec2eb80db034a152c2cf865f01863f4c227417596e2258439a895f181a259c6bd8c9d043505060d2838124c22eda04bcc8d0d8e1d1c783817516e22584621873512be30344b38bb31af632743998063012e0bcc2058bef0a6605040fe944284370bcc5f78140812f268c0b5809683c7283402441cd8a92) (ReplayFast.packedGroup 6 0xc8b740118006004c14e85bf005a0044088815104420484077812d05e6006c08385cf0b6e223c33986750e661cd426d401b80261e942ba80130b7e00b4008812d05e60444001822102a20d2c14e82cf017a0fc444988b9087633c40b280e9185605642e4880107da223a008c013000600b41a580bf005e0744079829d004e07642b4801b0b7e3fdc33e81f105e63bb44b08f13120201047fb89671af60bcc36382010062239c2a780cd051e0042017c013005e0b34001802d0696004c2df802f154a0bcc00d83b5053a009c57c85cf198216dc0d881d312fa20344bb8d27111602fc33e86ab044e04aa017c0130b7e006c1da8027000600b41a580bf0cfa0a7402386c71fee1ccc623896112ce257c4b585cf0baa32745d98b89101a26cc54e873514960d241798039005e3c4c26881fd18a9011e00d8027002616fc1da802d00060d2c14e89cb15fa2aa40e985cf05e625dc623888f0b6e349c06686730cea1a6418f832d1ee620fc1fd80ea80830e7c0c9402f88f209f2016c02d024204440828012805b004c01680f303a21b1c00d85bf1fee0a7401381d90ad21e844b38bb303a2004c2df82a7051a0a1434f8046805b004c2df801b076a009c00183f3053a01040168af903a6173c4bb8c4719024f040178208805b00b4020405f8f4a0c42020c0130b7e006c1da802700060fcc14e8b3115fa074c2e78977188e32049e38fe9005f4c8c42140278026000c2df83f3017e1e9400d802703a203cc0cf86c71fee0e7c17a854f12ce03245d99041037e010418b40278026000c2df83f3017e1e94013802f157a02f44b087890412514c9e0402f804e00b600985bf00060fcc3d28088804f004c00185bf07e602fc3d28ac1059202f4a29896100c9006e00980030b7e07a41f98ad715a62dc44b080bd0f4a2ac2009c013058e048407787470006054400d89831ae204e200dc0ff022202f400d40138006004c1a580bf0cfa009c0e28a95166e2d144eb8add155e1b1c7fb83b505e6259c4af896b11ce311c018824d1af62ecc5c4880d0e6a0fe43998039021e040c709885b046e075c0fe84c512b9009e0018013069600b431e80a301ea00bc02f806700be00bc0098003069603d405180bf0cfa00b431e802713862be4552919905e60016002853f1116349c066809919da013e05988b6804f0ed4001834b0e8e1b1c7fb8735191a013c7838c4712c2259c1fe83ff0bc2178c64e8d7b1766268c08781030886216c01386a112ba02d44a6406780060d2c5698a991f362b2c363806d02e2025a02fc02f0026000c1a580f501462cc44e58ad715fa08cc554402f80be15d40098003069603d405180bf005a18f4017804f13862a94002853f190203243c490412781013e1da800306961b1c7fb8735191a311c4b3895f12d60ff45d98c0d101a268c399804e80bf004c001834b01ea028c05f89cb049e017ca298c8100cb4f1c3c4402f8026000c1a580f501462b4c56b8a9900321c7436391f900fe14f2009c0030026071454a8b37168a00bc56e40638f524582017cff712c2458405e802e8073513c46781450205004e001803903a20ab40098003057603cc64681e903b63fdc4b38bb30c260fbc36380f9068a32e42cb403980060fcc01c832300c6000c4cf8385151629fc5478fd115061e2439a8c8d07fe25844b3895f188635ec5d98c0d0e6622440524063807200b4001806500e208244b0896712be25ac6408c431af63034406873500c6270c5698af914de140c1da8dcf0e6605ac16d86e10a560384650877c80c72584621873512d620344af8c0d12ce2ecc6bd8c9d064618f43a386c7191a018c1da8c9b064a143c027852b11223284403895d00cd018e001896118861cd44af8c0d12ce2ecc62b8d7b01020c8c31e89ab14c62b2c031816b01b60952038c20f0059019e23c894c80cb00b45988065041e3fa2032c00315ae00e457e802d12c2310c0e98254809f0ed46e78b950e8e1b1c03a804f07aa0b6c120404f80ea0f54126878105ee0dc440388708073000c1f9803900c900b600182b3005a04440aa80ff02a2088409080ef0e8e013c096822d00ce14fc7b680c90af2170c2c38106809f0acc01683230222000c0a880ff02fe04fc09c402d8566000c176804f014603d4038802d137609ec64080ce805b0acc00182ed009e03d403882d1005903d6001829f064101c6038802d8566000c176804f0146093c104896112be32046218c9d181a1cd40169265019e391430e80af1e762e5454c40718566000c176804f014602fca2980708147000c5458c61191a2a3a038c003009e0acc17693c70f12258464e8c81005a033c2d0807080bf000c8ce850315ad013e01c800305da0acc032830d00060bb402783851fa208ea027c2b10236000c176878912c2259c6408c431af6017c39a8733009e26ec567899915ea257478385250a69013e3c48961188608ec001804f1f35019605f80031b32184c0518065055a004a051cd9916e6151466880a280cb02fc00188670b862d7c35e8f07188e3e6c1da8fd080bf000c58d8ad70e2a2bf2027c7151c2d00e66cc8b730a8a0dba001c0030222048c01c805f0042000c64c804e807304c400180f50072017c0108065009f28340d040398262000c07782170006056402781070b8a000c02f8021007205740d0404f8006)))) (q (q (q (ReplayFast.packedGroup 6 0x52c29e8fc8802b004c00a8090804f2b1c1518d8115b9006e87491a0802f2c5c8ed92aa802b028400990cf00264494009844d0f12258464b8cdf04921e244b0873912be30344b38bb31dc2052c08c855d15ea164400a921e8027004c00b81d1033e07140d6801b03e208549384017802640343c4896112ce257c64b8c5717662e2466f8027005a2cdc2618aaf158e2cb453c84ef0e5a10d417d866903fa1ce45d681850662344c48084030a6211a405c8565043a005c131402d804e004c806878912c2325c66f895f171230341339097003e29bc3b68aa4804f006c009c00303ce004a00fc0c502962a8c8ff84050015004e009801f004b07440cf81c5037607240f882150d821e244b0895f181a2e243e18e3d0015007e009909704ce02843c4895f181a007c5968b1515461014617401f8f12258464b8cdf12be3034159814b162e185c0124013802607440e281bb039219a4360878912ce257c5d98c0d1ede007c00d40218d821e244af8c0d21a21f0c0f983ef0679007e0e2819f0f12257c6068e3d12ce2ecc4b08939064608940ad801f0a7a23040f4401f80061e244af8c0d038a14f461783ef0919004e009801b800606f45e640138006006c9ec82670796004c1ce8d9c80370dec00140138f12311c4b3895f0b9217545d98c0d162e26ec590813b162900462ae8590800b0c14001c0030022001407f8013004206443024013800a004c06a82c680271ef400281210006054407f81550222004434a8013025a08b416082f30a7e140c33e888b1a4e026445c88b71886303464d8735172a31cc736873302921fe2009c0130f7a0014034800501fe044400893e9008a01043a083ef059e05b43e14013842e00160088003000a0c540104005800a004454780130dbe2a04370810d14b9004e3c4895f181a25ac40680050026297400f87a90035007e00285bf152a2a3c0018a7f03b618ac86b88270f7e3bf200dc00504fd004e0088005000616fc13a86eb151e2a5453f878912be30345ca896b101a076c4cf801318c21f0c47982d918e61f143a093b1049635948348161015e03742994013800a16fc54a801100064fa4020874121ad0016002801303b2009c0a140138026001400d87a50389004e002801303e20bcc00183f301e602fc0088d75037e1b7c3c4896b101a257c5c48961114232740f4867d0d2a067c15b8203073e346c9f38cd280370044002801303e2000c1f980f3017e35d40df86df0f12257c5c48c0d03d21ef41fe8f8b0f863bac0f9874103ea42a43d482068027001400183f3017e03cc0088d75037e1b7c3c4895f181a004400983350389004e07980130f5207d47ee8d048027000c0f48011033e094c40b8d70800b000c1f980bf002200b4002802700261b7c1fa8af1035204dc0a04013804e001400f801b00260ed400183f30f12311c4b0803100be0a72018cb0305ae00aa013c00307e602fc4708010800b00b400f801b0026000c1f980bf0cfa004434a8031004e1b7c56f8a9b135e0bcc1fe8004808f14f464a40318022007c00d801300060fcc05f86e920aa12dc3a086b703e600c412b92ca80630bcc5194027804e00b40188548804f1ef4016801f0036000c1f980bf0022009c6e086df0226095c54d8ab3017a04ba016c01f00060fcc05f80930021007e02387a5009e007c00183f3017e00446ba801b00260ed45788aaf0dbe0bcc016404f808e007c0b94047803e004400183f3017e35d400d80130056011c1fa81a900a1011e009801b00060fcc69f83b5005b311c44d854e80572d144eb8af1155e2b1c36f84ea803f000c1f980bf002235d400d80130cfa1a5400f854900560fd4112802d0dbe2a6c4d782f307fa1c4428187070356222c0a788b7013100b63de801b00260ed400183f3017e19f4008869513964674554850305e614fc388888b1a4e0f3c1138ced057a013a015c7bd0036004c00183f30f1200c464089cb233a140a00fc01b00060fcc00f80270dbe2a6c0618ab2804f006c69f80030f7a370400983b507e61e242a78c810056140a00fcaa901862b0200dc01b00260ed400183f3017e004400f8027008e018c370802d00820fd415c8a78805b009c00183f300260ed400d801f008e018c3708011066a00b2031c789188e25842e78e490621011e013801b00060fcc05f80110f7a00c4370802d00823a541fa4041a7d22dbc6e48044804f007c0088e950b81007e00183f3017e00446ba8027003e01044b0878907ea1b7c022839515e1010605e871d05fe1e94031401f804e000c1f980bf002235d45a287a5003d009e00183f3017e00446ba801b004e00c41fa86df27d22dbc022874107de37243e1816d156500c600983b500060fcc3c48c4712c2257c4b585d5193a30344068735064a373c017cb9501b9009e00183f3017e00446ba802705860fd2013c9cb00060fcc008801b00260ed43c48c47190217242818b1b07de097200dc29d004e006c3708549005b52a416180108037006c14e8b450a9200441459244804f006c00983b500060fcc3c48c4712c202f42a48255045d006e14e800307e602fc0088d7500360fd429e81248037000c1f98549053a004c1da878912c2320464e80bd064a2b04563871d0a0614f48e440138006004456b80130dbe2b24370810d14c5004e00183f30f12258405e8ab10f52) (ReplayFast.packedGroup 6 0xbec01c81d916e207742b4896118c6240433481ba8073000c0f381dc8063019402093c700260a74018878912c2310c01c85cf255101ae00186d701f605ea01cc003004e004c314803100ca01049e385c10f1225ac40689671af601a401c827080d34fd4565403980ca01a437087330062009c5658af913662ad41d282db1b021cd401c84410b8640144ae406980ca00c4009829d16622bf436785cf00cd0106001804118c61304032803100260a7403a806904122584621806b00da173c3d0916480db01b457c406b80ca01a4104896718ae25846218031157a269c5588ab5152e298436388910e66343439a81031e8101a65988ac1029a29cc9388aa880cb004c013803f8b8e000c0048033007d00c600180650e8600c40134065802601a4050878912be2e24013806509ea1cb45608ad7194e2aa2032c065002501a60138069004e01ac038c2d5000501ae816801280d3000c0718377034a04740f389fe80cf2b046c08ad680cb001419d402780ca009c0e4801301160724165800306f601d40ee402780ca009c11c4065802601c40328e330006014c14e406580ca01c40358013006a09247f4895f171201a4033407180d6004c14e93d512c2310c04080711c66004c03593d512c2310c14e8027010101ae0018013053a01ac9e3878912c2310c03f807701034a742e48b7a80ff01ac0138e3280d7000c009829d00660dec63180a1212e1e244b08c43253a173c0354075856a000a038c003012a0022036ca67153a481c938406b95961f6c57a406980060d9414e80530555019e8fe859d22fa1132032c00306ee010400980950012349471940419dc6004a013c00306ee0a6a009c027002607440e2820b0639005629e81f48027009c009801500822cdc4eb8ac715ba2d1436384eb1b022abc2e78063160501060018015002601044e18abd1662137c3c48065041101060018015004e004c33e806700d20fdc64689cb00824f1c3678c6314e501a64d38ac10d8e3234399873507fe01d2033cab113562b5c26f8b7080c71d740014015802a14f410f4015802a14f422f40158006009c009867d0a7a018c6468ac113962b5c12d801500cb318c9e34063a3921c740f08ad6808f318c001404187ee0052013c027038a07440798c8d07de3be410a403180062ee4a468047008203ea013c0270062433c58192c310a6000a030c003203e3e72027d1030005011e24c806f0616000ca46869103d603ea013c003004e4f1c42980270d7a004c9e38b5f280101160848a72804f009c3c4895f181a01140628047009e017e4d184df1551011e013878912be30340228049008e0fbc77c84052462185c55040478f8630bc4cc40458f12257c01380450c7a006c12a804680a3000c1b0806b07ae055c98782ea809f257c5c48c0d04262582022c003006202b409940418006125c0729040806b35ac0014031804a004a016c86b0005009e0138abd0d8e2b02013c0130f122584621801f156a009c4e4839d006a000c1b0930f037a0c62013c01f089a0fa40108034804b000c1bb8d24803f364c0014015991a1e246c0895f12d60054606880d1b423ccc28787ce802b0fdc4794013802a00940138dc100262c8c5968c8d164d004e00a8025004e3704009801f166e2c0c5638add155e19a436083a505f616dc3c4896112be25ac47988a101962e2440687390e460e441c983691cc9007e00a8025004e37040099097003e270c0188ad2803f00540128027212e370400986c10f1225844b3895f192e2ecc6068b8919be1ce4992801f0232011400d802d1531009600a801303a2067c0e281bb004a07640f886690d8218f417d878912c2257c48085690035009e00a80270c7a01045918b2d157626fc551804f12c2257c6068b89003e006a027c0030f12001c9ec401b880a0bec6068b8900362862020d127002a004c0208003000e16f200dcea918e6006a020c0270c7a005400986690d821cb43c4896112ce257c64b8bb3181a2e2466f9325100e01040a58045038610141c34045953a3f1417d899c8083005400980358006001c1f44027800600540098132803739b42994015802a004c0e2819f003607a4105800503760744360878912be30346b882451b42323433489671766201ca4b896b101a258447a81d904023ccc29e8569018a16ac51d8901046e20cc49d8303063e1cf423d805b0a1e00d200dc00303760744360878912be30340e282ad21a21f0c0f983ef2541005600180150026009c00d8b23165a2b4455d89bf239a2bdc13c8c8d05c61e2200dc0270026006c59b8b03158e2b743608d8102ee27da00dc0270026006c4e18abd15a648dc018caf9014200b61d287891b02257c4b588f30bc230344068739113a35c46e782a90871006e360878912c2325c66f801b004e1b043c489671766257c606932512c2325c39c8cdf0e6e0054558807504a9009e00180150c7a02840138b23165a2aec4df878912ce257c5d98c0d292e2c9c96c84df191a1f041f784090c5e4a82013c0a9224e1b043c48961192e337c00d90968043000c517929903bd006e0a58266802f167c14b401580260c340098015201a4f544b08c971886337c01080170036009c0018967176611340a580608043004c8928013219e005480693d512c2325c66f895f12ce2ecc009844d04921ce460680210232)) (q (ReplayFast.packedGroup 6 0x2e2a48008800f00243d2800306ee00241e1800b06364fac29480d72326001c0d681d9038a03cc3708073119601643c4895f181a00440fa81951a0a184c69b40118f520022003c00300120f0c00593eb0022232c0039193002b1ea404c4011800600241e1800b27d60042005c0030012464c3d2801503b2002c00180090f4a00548c98238802b000c004801523263774005c0030012002c4658007002d0056001800b001200468c981150266000c1bb83c308260f340788453033203b41cd808f0a920c6c09a80d68017000c004919300be113a004c01500160d1c01d800916ae0174008801b8556000a00ac0030076318c3a1801500360024005859f228a0d4454d401b8012453c005401580061b5c0048091002a002600180330016017400d800900a900ee81680108067000c019805d0022171c719401b800632ec00840198082000a008c00b0022006400d8b568033000c00c90bb00160044032803b08e6019c23982050da64f7a033c72d09e90066001800b0022019401d8dc108e600641a883870e86318c90e806880cb000c36b806500220242032c0110029004e363905e8023000c02e80110016004c003805580aa167c5328353153501569128a66809b000c80f940a807f000c0d2935318760154a568332802300fc032804d05be002c008803f00ca01341a3809900c3000c0f581a500c21a4428b851b091e197c12184b904ee026a032c003007e094402fc033002d00fe01f8011800602b4008405d8006002c1a3829a80b306b41a981f080833bdc16283071b7e03e4624807e807f079c001403b83d20d440f8403183d20d6c0d6401b8862000a00ac03b0005004e0248003001602b40098007071d004e001801182663ca45ae851b1cad002e00a80110016004c00d81bf0006167c2d081d903922d74615807b04622edc248902303da09ac6a4401b8026238400ad02d0023002c0cf8013038a03cc00d81bf006200440f88215002a06fc36f81c51aee06fc36f87891d2e1f0c3a08c2f12be32045c48d451f9a07cc85481ad13fe00fc0f482db02f100fe074804f039100560f881c5002a26146938fcd062e03a40da4015838a3bac00a4011800600c400580f3003606fc0e2819f002642ec0d68011007e07a41058d5905b6257c6068e97185e32040bc403f837e01e418b403987de1f0c617874102a60722008c003001600c400990bb035a006c0df819f002207a407981c50a7a07d415789a504aa0722008c013006e106c83d8010806f51840014031801603cc00d81bf0dbe07140cf8201002606ec3c4896112be22846068b891d2e00c40f8821505f63da450c8b851a8a3f347368c730e8206dc042821d1096219443d803701b216c425681b3073100de17d809d036609a41438059267500c600581c5033e03cc00d81bf0dbe1e244af8c0d006207a47ee889c8063002c079801b01fa004c04482bf018d006e00581c5033e004c00d86e9006207c410a82fb096e356c82a40318006004c00d800b01e6071485d806d0359006e00580f3038a067c00981bb16d2257c6068b89007207c45c28d450e8207cc03e400b800a000c009800b053a006c0188041085242ec3d08c9507ea0254851916f07e20bec3c483a51b0223cc4b0895f12d622845c4880d075a0e441c98cf91cca16b419482a511de029c43982888017006c0188041001600dc4b08c4300ba00fc4e490f10006004c0208031001600dc4b0805d007e173c00d90bb07ea019c47a85690f9a025a02ec041001614f404c400b8006006c01880410026002c85d871d07ea0174033402b85fa0372005c003008200c400990bb07ea1e244b5880d12be2e246068c8112c2017c00d8d2506ca3704015807700ca34cc5df8c2f1e761ddc310817900162ac202fc003002600c429e801b008242ec1fa878912c2310c8b2805d8b86017a00dc0930082006c3d08098806f000c02e87888037000c04980310082004c85d83f50f12027c00d803f07d200dc00180410062004c85d83f50f1225842e788f50ad21f344af8b89181a01dc26f92c28037000c04f80410062004c85d83f50f12257c043863d0a7a4584851801b1929027e02480868133170438e83d0812f137c1f440878126021a04ac7330e522ce2049c0250061022e02a8002806327dc3d0804104de1e244b08c430a7a00c494e85c30b9e017c01fc9b3007d017e794800280631e8400980410062031c044805f198d022600183610b4e447c61688e924f21d8ca71405f808209bc3c4895f1712303429e870500ee12144af8b8900bd00c63d0804104de1e244af8b89181a004c15f853d0e0a01dc39689bf006101de0098695168a01dc5604087808238ca040c5cf061d00ae0158adc80ef01dc554407f800651847d78219010e035c0c0407785f6027a020c01311c2010203ad0bb000501b637080d280cb0a4c278404193ee1e844fb8013008200e46e084b717062fa4a1681870d7a520427a878900fa257c0f98b890e5a4e7a020c0030026010419a8008807f2c0c01f8ab480bf017c26f83291f9901060018039000d00fe26f8afc80733a540094031998e1cb426f8b2c804f4d4c00140138026009c0188039037e0be4001862901c630ac5ae8f290b22410c23785f9204612740f380fb277d00e60018027002600c40e8819f007e03cc14e807503e2) (ReplayFast.packedGroup 5 0x66001812d059e00f480b4017804e1a2424a807a802b000c09040138006016c01b817d0031004600181268003000c000400b800602aa004c00302a9001e0888003800603cc003827300221b8403a81ac800f000c009800b0126001c004801503b2020c3d48194802b015402940138126000c023808f05bd001e0018009000e002c3d281c50126018c0ec805b01e601e477b810107de004c0188789191a257c0e88c0d12ae00e2009c20f00e5004605093c7008e004a001c0110006024c470800900aa0052008c0170022004e0098044802300243d28009000e000c049801100aa00a42e0801716ae1e244af8c0d0036167c5658a9d15f2241c5814029801213043d2801b8012001c00180930022152402a801716ae006c623878912ce315c014856912c223d43e6896b101a23fc148863d00761ccc01780330772043c0c5881510a2012c02082d300562cdc6868a7880571e244af8c0d005500ce003803315b900be003878912be303454c8aaf07720bf4017403b8012000c049801100aa19f401d8b4480530a4456589b315fa2a745338af907721eda00dc00716ae000c31e85cf0ba6175414a87b113662bf454e8a67072e448439a82db12d6062c406885102cd005e00480030126015402380148023005c03540038006024c089801100a6002a006c00d00d1000e00480030f4a0aca001c077000600a40038b5700fe261464082090df609ea001c0290016020403b8093000e002402d801b1dee000c17783ef00da1ea41ce91c11ed901fe0038fa925960ff43e18e170b3a266203bc0290126011c71940298126023c03b803500a6161c07d802900fd024e08b8008800706f40014091912a000a029c0530005023e3a1800281131d6c00140878666000a042c9df000501fea468002800b00142e8407da03e000a03dd0c7000501e67d7800280ef038c001406d8632000a034c00501a1019e0f6800280cb0794001405f83d6000a02ec3750005016e1b2800280b30ddc001403b8b3e00ea02ac00301c62d745db8499249501060cb816902c608d201dc0050f12257c606896111fe310c47a8c81000e00241c485690b9e1f344e4829100660bf4448803b18e61b743e781d50a1a14242c0816f01623aea01dc78912c2310c448895f181a0bf44e482910ad2173c47a87cd11fe00241c483ff233219241804033800a258462189c9052215a42e788f50f9a257c60688ff190200241c48a9915a600cc32a83db0c92016c310823711520efa019c005052200241c48acb15a62a642e8856907b6192432a8147027a18842c085b9018208da00bc00306ca3ebc77b80f90202409a008cc350011))) (q (q (ReplayFast.packedGroup 4 0x260c47b8d23188623fc7098891014e043c1f38437106e002c2e7800d0b01009e0d387a5000600540778021025a057c0fe8005048e04a40a882c7045a1d1c3f794d2804b001c00180570006001c0108005004a1ea40d34025811e0062010c0070006015c3d0801500060b1c0778005004a041c3a38020804b018c00c40118006001c02b87a100060054008810701de0b1c3a380050043001c00180570a7a1ea42e782988023004403880188023008400a800301de0b1c3a38159000a041c00880ba804300d400c4005800e000c02b87a10009006600a800301bd0016001800700ae000c10b80050216006407d89ff004a041c2cd81590037016401f40198006017401681070b3601840ac40058006001c02b8007002a000c00280ef042e011c094815f003201c408385cf0ad2006c26082c70f52000c00a800700121ccc39a812d03fa1d1c167803d1ebe3244618898513060ebc3398d2311fe040c35388d1186d006e02480048033000c0778217000a00540038003004204b4163874700ae1ea4046804700fa057c0fe8019068e01b4033807a800b0054003800301de0b1c3a38217086a056400586170b921f0439a8733130a260c69188ff008e057c0948d4d03ee001401a8106800b005400487470ad208d409e80050716141c1c686731cf5) (ReplayFast.packedGroup 3 0x1b45bb84710a2e493c38c82770971005e002806f01ee52040058087210a13ec3564013801627fc00d80188023001400c86e9002d003e001801902b214f4007810b0b36014c083400f800600140078018801b001400680130092003600182cf02b2003408582830a7a014c00c400d800e000c002811502b20b1c00c8d750a7a041c30b800d02a23e1c4b89055181a1d043e3400d800a006402880430111002e00a8007000a000c396807501cd001600380030042001401380070006015c3d08003002a0024003801900be1a4423b87330e6a1c74077801102161b240128107004204b40028151058e08b43a387c3130a)) (q (ReplayFast.packedGroup 2 0x1c0048003059e0064005815f058e0034096803d080a00140a88247074a0b6c7d381f91c0a22ec45c88b704be349c62188a1181a404467c8dcb1bae31cc73680e903e6047c05b864f010a0074083845d0a8d0016002800f003e0044009800b13fe00640d28059009e022c07b9481009a005c01180650122) (ReplayFast.packedGroup 0 0x43d487a1002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h76 h107 h120 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z916,Z3963,Z916,Z916⟩,Z1544,Z2371⟩,⟨⟨(R u7 Z296 7),Z3547,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4051,Z1057,Z1057⟩,Z1715,(R u54 Z2548 54)⟩,⟨⟨(R u107 Z519 107),Z3735,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u57 Z1234 57),Z4121,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1901 u69 69),(R Z2698 u120 120)⟩,⟨⟨(R u71 Z726 71),Z3881,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u76 Z1418 76),(R Z2142 u58 58),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z3983,Z949,Z949⟩,Z1569,Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3591,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1110,Z4069,Z1110,Z1110⟩,Z1744,(R Z2615 u59 59)⟩,⟨⟨Z584,Z3771,Z584,Z584⟩,⟨(R Z1321 u122 122),Z4146,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1962 7),(R u54 Z2757 54)⟩,⟨⟨(R u76 Z778 76),Z3908,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1483,(R u44 Z2240 44),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z4001,Z977,Z977⟩,(R Z1613 u64 64),Z2437⟩,⟨⟨(R u65 Z396 65),Z3619,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),(R Z4086 u120 120),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1799,Z2649⟩,⟨⟨(R u6 Z644 6),Z3823,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4162 u120 120),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u65 Z830 65),Z3926,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,(R Z2324 u105 105),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3500,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,Z4034,Z1009,Z1009⟩,(R u1 Z1647 1),(R Z2484 u108 108)⟩,⟨⟨(R u76 Z460 76),Z3665,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1187,Z4104,Z1187,Z1187⟩,(R Z1847 u108 108),Z2665⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,Z1402,Z2048,Z2843⟩,⟨⟨Z876,Z3945,Z876,Z876⟩,Z1526,Z2346,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3333,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z925,Z3967,Z925,Z925⟩,Z1550,Z2377⟩,⟨⟨(R u71 Z302 71),Z3564,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4056,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1721,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u76 Z558 76),Z3746,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1281,Z4134,Z1281,Z1281⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2704 54)⟩,⟨⟨(R u71 Z732 71),Z3885,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3385,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z3987,Z953,Z953⟩,Z1578,(R u107 Z2414 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3599,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1120 7),(R Z4073 u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,(R Z2620 u59 59)⟩,⟨⟨Z596,Z3776,Z596,Z596⟩,⟨Z1339,Z4150,Z1339,Z1339⟩,(R u7 Z1971 7),(R u54 Z2761 54)⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,Z1487,Z2276,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z986,Z4005,Z986,Z986⟩,Z1624,(R u44 Z2446 44)⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,⟨(R u71 Z1156 71),Z4090,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,Z2653⟩,⟨⟨(R u6 Z651 6),Z3827,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1376,Z4166,Z1376,Z1376⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨Z849,Z3930,Z849,Z849⟩,Z1511,Z2332,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3508,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z4039,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1655 1),(R u57 Z2490 57)⟩,⟨⟨Z474,Z3690,Z474,Z474⟩,⟨Z1200,Z4108,Z1200,Z1200⟩,(R Z1851 u108 108),Z2676⟩,⟨⟨(R u7 Z695 7),Z3863,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R u57 Z2070 57),Z2850⟩,⟨⟨Z884,Z3949,Z884,Z884⟩,Z1531,Z2355,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3351,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,(R Z3972 u120 120),Z931,Z931⟩,Z1558,Z2381⟩,⟨⟨(R u71 Z310 71),Z3572,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4060,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1727,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u76 Z565 76),Z3757,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1293 u58 58),Z4138,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),Z2712⟩,⟨⟨Z749,Z3897,Z749,Z749⟩,(R Z1450 u61 61),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3408,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z962,Z3991,Z962,Z962⟩,Z1584,(R u107 Z2419 107)⟩,⟨⟨(R u1 Z373 1),Z3610,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1127 7),Z4077,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2639⟩,⟨⟨Z612,Z3786,Z612,Z612⟩,⟨(R Z1346 u59 59),(R Z4154 u120 120),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1977 7),(R u54 Z2766 54)⟩,⟨⟨(R u1 Z802 1),Z3916,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,Z2289,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3472,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z993,Z4009,Z993,Z993⟩,Z1634,Z2464⟩,⟨⟨(R Z442 u12 12),Z3644,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1170,Z4095,Z1170,Z1170⟩,Z1828,Z2657⟩,⟨⟨(R u70 Z667 70),Z3832,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1382,Z2019,Z2817⟩,⟨⟨Z860,Z3934,Z860,Z860⟩,Z1516,Z2336,(R u125 Z3251 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3515,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4043,Z1037,Z1037⟩,(R u65 Z1673 65),(R u57 Z2499 57)⟩,⟨⟨(R u76 Z503 76),Z3703,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R Z1215 u120 120),Z4112,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1866,Z2683⟩,⟨⟨(R u7 Z703 7),Z3873,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1410,(R u57 Z2083 57),(R Z2857 u120 120)⟩,⟨⟨Z894,Z3953,Z894,Z894⟩,Z1535,Z2359,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z3976,Z939,Z939⟩,Z1564,Z2386⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3579,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4064,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1736,Z2598⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z3763,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4142,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u70 Z1946 70),(R (R Z2749 u113 113) u118 118)⟩,⟨⟨(R u76 Z771 76),Z3902,(R u76 Z771 76),(R u76 Z771 76)⟩,(R Z1454 u61 61),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u125 (R u121 Z3132 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3997,Z973,Z973⟩,(R Z1609 u64 64),(R u107 Z2427 107)⟩,⟨⟨(R u1 Z383 1),Z3615,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u107 Z1783 107),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3803,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1356,(R Z4158 u120 120),Z1356,Z1356⟩,(R u71 Z1991 71),(R u54 Z2771 54)⟩,⟨⟨(R u1 Z811 1),Z3922,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1497,(R Z2301 u61 61),Z3200⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3489,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4013,Z1001,Z1001⟩,Z1638,Z2471⟩,⟨⟨(R u76 Z451 76),Z3654,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1178,Z4099,Z1178,Z1178⟩,Z1835,Z2661⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1390,Z2034,Z2821⟩,⟨⟨Z870,Z3938,Z870,Z870⟩,Z1520,Z2341,Z3291⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3522,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),Z4047,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,(R u57 Z2506 57)⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3725,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,⟨(R u57 Z1226 57),Z4117,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,Z2693⟩,⟨⟨(R u71 Z717 71),Z3877,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1414,Z2124,Z2865⟩,⟨⟨Z903,Z3957,Z903,Z903⟩,Z1539,Z2366,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3327,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z919,Z3964,Z919,Z919⟩,Z1546,Z2372⟩,⟨⟨(R u7 Z297 7),Z3548,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4052,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1716,(R u54 Z2554 54)⟩,⟨⟨(R u76 Z554 76),Z3737,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R u57 Z1235 57),Z4122,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1902 u69 69),(R Z2699 u120 120)⟩,⟨⟨(R u71 Z727 71),Z3882,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1419,Z2161,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z3984,Z950,Z950⟩,Z1571,(R Z2404 u43 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3593,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1113 7),Z4070,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,(R Z2616 u59 59)⟩,⟨⟨Z586,Z3773,Z586,Z586⟩,⟨Z1322,Z4147,Z1322,Z1322⟩,(R u7 Z1965 7),(R u54 Z2758 54)⟩,⟨⟨Z781,Z3909,Z781,Z781⟩,Z1484,(R u44 (R (R Z2246 u12 12) u43 43) 44),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3427,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4002,Z979,Z979⟩,Z1614,Z2439⟩,⟨⟨(R u65 Z399 65),Z3620,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u44 Z1801 44),Z2650⟩,⟨⟨(R u6 Z647 6),Z3824,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1373 u123 123),(R Z4163 u120 120),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2000 71),Z2807⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3927,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,Z2329,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3501,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4035,Z1013,Z1013⟩,(R u1 Z1649 1),Z2485⟩,⟨⟨(R u76 Z463 76),Z3670,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1189,Z4105,Z1189,Z1189⟩,Z1848,Z2666⟩,⟨⟨(R u7 Z688 7),Z3860,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,(R Z2060 u120 120),Z2844⟩,⟨⟨Z878,Z3946,Z878,Z878⟩,Z1528,Z2348,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z3969,Z926,Z926⟩,Z1552,Z2378⟩,⟨⟨(R u71 Z303 71),Z3566,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4057,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R u76 Z559 76),Z3749,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1283,Z4135,Z1283,Z1283⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2706 54)⟩,⟨⟨Z735,Z3886,Z735,Z735⟩,Z1431,(R (R Z2168 u105 105) u122 122),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3386,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z3988,Z954,Z954⟩,Z1579,(R u107 Z2415 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3602,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1122 7),Z4074,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1768 u43 43),Z2626⟩,⟨⟨Z599,Z3778,Z599,Z599⟩,⟨Z1343,Z4151,Z1343,Z1343⟩,(R u7 Z1973 7),(R u54 Z2762 54)⟩,⟨⟨(R u1 Z795 1),Z3913,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2280,(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3446,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z987,Z4006,Z987,Z987⟩,Z1626,(R u44 Z2448 44)⟩,⟨⟨Z427,Z3635,Z427,Z427⟩,⟨Z1158,Z4091,Z1158,Z1158⟩,(R u44 Z1819 44),Z2654⟩,⟨⟨(R u6 Z653 6),Z3828,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1377,Z4167,Z1377,Z1377⟩,Z2011,Z2813⟩,⟨⟨Z854,(R Z3931 u120 120),Z854,Z854⟩,Z1512,Z2333,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z4040,Z1031,Z1031⟩,(R u1 Z1659 1),(R u57 Z2493 57)⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3696,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,⟨(R Z1212 u120 120),(R Z4109 u120 120),(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1852,Z2677⟩,⟨⟨(R u7 Z697 7),Z3864,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u76 Z1407 76),(R u57 Z2072 57),(R Z2853 u120 120)⟩,⟨⟨Z886,Z3950,Z886,Z886⟩,Z1532,Z2356,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z3973,Z933,Z933⟩,Z1561,Z2382⟩,⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4061,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u76 Z574 76),Z3758,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1294 u58 58),Z4139,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),Z2713⟩,⟨⟨Z755,Z3899,Z755,Z755⟩,(R Z1451 u61 61),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3412,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z964,Z3992,Z964,Z964⟩,Z1586,(R u107 Z2420 107)⟩,⟨⟨(R u1 Z376 1),Z3611,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1129 7),Z4078,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u107 Z1777 107),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3787,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1347 u59 59),Z4155,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1978 7),(R u54 Z2767 54)⟩,⟨⟨(R u1 Z804 1),Z3917,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,(R Z2297 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3473,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,Z4010,Z996,Z996⟩,Z1635,Z2465⟩,⟨⟨(R Z443 u12 12),Z3645,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1172,Z4096,Z1172,Z1172⟩,Z1829,Z2658⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1384,Z2025,Z2818⟩,⟨⟨Z863,Z3935,Z863,Z863⟩,Z1517,Z2337,(R u125 Z3252 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3517,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,(R Z4044 u120 120),Z1039,Z1039⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3707,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨(R u57 Z1220 57),Z4114,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1869,Z2687⟩,⟨⟨(R u7 Z704 7),Z3874,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u76 Z1411 76),(R Z2086 u43 43),(R u54 Z2860 54)⟩,⟨⟨Z898,Z3954,Z898,Z898⟩,Z1536,Z2360,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3977,Z942,Z942⟩,Z1565,Z2390⟩,⟨⟨Z315,Z3581,Z315,Z315⟩,⟨(R u70 Z1097 70),Z4065,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,Z2601⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z3765,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4143 u120 120),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1949 70),(R u54 Z2754 54)⟩,⟨⟨(R u76 Z772 76),Z3905,(R u76 Z772 76),(R u76 Z772 76)⟩,(R Z1475 u89 89),(R u44 Z2234 44),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3418,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z3998,Z974,Z974⟩,(R Z1610 u64 64),Z2432⟩,⟨⟨(R u1 Z385 1),Z3616,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z4083,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u107 Z1786 107),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3810,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1365,Z4159,Z1365,Z1365⟩,(R u71 Z1993 71),(R u54 Z2776 54)⟩,⟨⟨Z814,Z3923,Z814,Z814⟩,Z1499,(R Z2302 u61 61),(R (R Z3210 u118 118) u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3491,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4014,Z1002,Z1002⟩,Z1639,Z2477⟩,⟨⟨Z454,Z3656,Z454,Z454⟩,⟨Z1181,Z4100,Z1181,Z1181⟩,Z1837,Z2662⟩,⟨⟨(R u70 Z676 70),Z3841,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1393,Z2038,Z2823⟩,⟨⟨Z872,Z3939,Z872,Z872⟩,Z1522,Z2342,Z3293⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3524,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1053 u69 69),Z4048,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,Z2511⟩,⟨⟨Z512,Z3729,Z512,Z512⟩,⟨(R u57 Z1229 57),Z4118,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1884,(R Z2694 u120 120)⟩,⟨⟨(R u71 Z720 71),Z3878,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u76 Z1415 76),Z2126,(R u54 Z2872 54)⟩,⟨⟨Z905,Z3958,Z905,Z905⟩,Z1540,Z2367,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z3965,Z921,Z921⟩,Z1547,Z2374⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3550,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4054,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1718,(R Z2565 u58 58)⟩,⟨⟨(R u76 Z555 76),Z3739,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1269,Z4132,Z1269,Z1269⟩,Z1905,Z2700⟩,⟨⟨(R u71 Z729 71),Z3883,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u76 Z1420 76),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3382,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z3985,Z951,Z951⟩,Z1572,(R u107 Z2409 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3595,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1116 7),Z4071,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1747,(R Z2618 u59 59)⟩,⟨⟨Z587,Z3774,Z587,Z587⟩,⟨Z1328,Z4148,Z1328,Z1328⟩,(R u7 Z1967 7),(R u54 Z2759 54)⟩,⟨⟨(R u76 Z784 76),Z3910,(R u76 Z784 76),(R u76 Z784 76)⟩,Z1485,(R u44 (R (R Z2247 u12 12) u43 43) 44),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4003,Z981,Z981⟩,Z1617,(R u44 Z2440 44)⟩,⟨⟨(R u65 Z405 65),Z3625,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1803,Z2651⟩,⟨⟨(R u6 Z648 6),Z3825,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4164 u120 120),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2002 71),Z2808⟩,⟨⟨Z845,Z3928,Z845,Z845⟩,Z1509,Z2330,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3505,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4036,Z1019,Z1019⟩,(R u1 Z1650 1),(R Z2486 u108 108)⟩,⟨⟨Z466,Z3686,Z466,Z466⟩,⟨Z1191,Z4106,Z1191,Z1191⟩,(R Z1849 u108 108),Z2667⟩,⟨⟨(R u7 Z691 7),Z3861,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u76 Z1404 76),(R Z2061 u120 120),Z2845⟩,⟨⟨Z880,Z3947,Z880,Z880⟩,Z1529,Z2351,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3339,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z3970,Z928,Z928⟩,Z1553,Z2379⟩,⟨⟨(R u71 Z308 71),Z3568,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4058,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1724,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u76 Z561 76),Z3752,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨(R Z1291 u58 58),(R Z4136 u120 120),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u54 (R u6 Z1924 6) 54),(R u54 Z2707 54)⟩,⟨⟨Z739,Z3895,Z739,Z739⟩,Z1434,(R (R Z2169 u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3388,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z955,Z3989,Z955,Z955⟩,Z1582,Z2416⟩,⟨⟨Z368,Z3603,Z368,Z368⟩,⟨(R u7 Z1124 7),Z4075,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1770 u43 43),Z2627⟩,⟨⟨(R Z601 u5 5),Z3780,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4152,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1974 7),(R u54 Z2764 54)⟩,⟨⟨(R u1 Z798 1),Z3914,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2283,(R u125 Z3155 125)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3469,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z990,(R Z4007 u120 120),Z990,Z990⟩,Z1629,(R Z2459 u64 64)⟩,⟨⟨Z431,Z3641,Z431,Z431⟩,⟨Z1163,Z4093,Z1163,Z1163⟩,Z1822,Z2655⟩,⟨⟨(R u70 Z661 70),Z3829,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,Z2013,Z2814⟩,⟨⟨Z856,(R Z3932 u120 120),Z856,Z856⟩,Z1513,Z2334,(R u125 Z3240 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4041,Z1032,Z1032⟩,Z1661,(R u57 Z2496 57)⟩,⟨⟨(R (R Z498 u12 12) u43 43),Z3697,(R (R Z498 u12 12) u43 43),(R (R Z498 u12 12) u43 43)⟩,⟨(R Z1213 u120 120),Z4110,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1857,Z2681⟩,⟨⟨(R u7 Z700 7),Z3866,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1408,(R u57 Z2074 57),(R Z2854 u120 120)⟩,⟨⟨Z889,Z3951,Z889,Z889⟩,Z1533,Z2357,(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3353,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3974,Z935,Z935⟩,Z1562,Z2384⟩,⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4062,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,Z2594⟩,⟨⟨(R (R u76 Z575 76) u108 108),Z3759,(R (R u76 Z575 76) u108 108),(R (R u76 Z575 76) u108 108)⟩,⟨(R Z1295 u58 58),Z4140,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),Z2719⟩,⟨⟨(R Z760 u12 12),Z3900,(R Z760 u12 12),(R Z760 u12 12)⟩,(R Z1452 u61 61),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3413,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z966,Z3993,Z966,Z966⟩,Z1587,(R u107 Z2421 107)⟩,⟨⟨(R u1 Z377 1),Z3613,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1130 7),Z4079,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1778,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z628 u69 69),Z3789,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1348 u59 59),Z4156,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1979,(R u54 Z2768 54)⟩,⟨⟨(R u1 Z806 1),Z3918,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,(R Z2299 u61 61),(R u125 Z3187 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3483,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4011,Z998,Z998⟩,Z1636,Z2469⟩,⟨⟨(R u76 Z448 76),Z3651,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1174,Z4097,Z1174,Z1174⟩,Z1831,Z2659⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,Z2028,Z2819⟩,⟨⟨Z866,Z3936,Z866,Z866⟩,Z1518,Z2339,(R u125 Z3253 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3519,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4045,Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2503 57)⟩,⟨⟨(R u76 Z506 76),Z3708,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u57 Z1223 57),Z4115,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),Z2688⟩,⟨⟨(R u7 Z706 7),Z3875,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1412,Z2117,(R u54 Z2862 54)⟩,⟨⟨Z900,Z3955,Z900,Z900⟩,Z1537,Z2361,(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z3981,Z945,Z945⟩,Z1566,Z2392⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3582,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z4066,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1742,Z2607⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z3767,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4144,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1952 u118 118),(R u54 Z2755 54)⟩,⟨⟨Z775,Z3906,Z775,Z775⟩,Z1481,(R u44 Z2235 44),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3422,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z3999,Z975,Z975⟩,(R Z1611 u64 64),Z2435⟩,⟨⟨(R u1 Z386 1),Z3617,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u107 Z1789 107),Z2647⟩,⟨⟨(R u6 Z641 6),Z3816,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4160,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1994 71),(R u54 Z2777 54)⟩,⟨⟨(R u65 Z821 65),Z3924,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R u125 Z2305 125),Z3211⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3495,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4032,Z1003,Z1003⟩,Z1640,(R Z2482 u108 108)⟩,⟨⟨Z457,Z3661,Z457,Z457⟩,⟨Z1184,Z4101,Z1184,Z1184⟩,Z1841,Z2663⟩,⟨⟨(R u70 Z677 70),Z3854,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1398 u12 12),Z2039,Z2824⟩,⟨⟨Z873,Z3940,Z873,Z873⟩,Z1523,Z2343,Z3294⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3545,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1054 u69 69),Z4049,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1707,Z2541⟩,⟨⟨(R u107 Z513 107),Z3730,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1231 57),(R Z4119 u120 120),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1886,(R Z2695 u120 120)⟩,⟨⟨(R u71 Z721 71),Z3879,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1416,(R u44 Z2130 44),(R Z2884 u64 64)⟩,⟨⟨Z907,Z3961,Z907,Z907⟩,Z1541,Z2368,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3331,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z924,Z3966,Z924,Z924⟩,Z1549,Z2376⟩,⟨⟨(R u71 Z301 71),Z3563,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4055,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,Z2583⟩,⟨⟨(R u76 Z556 76),Z3742,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1277,Z4133,Z1277,Z1277⟩,(R u6 Z1909 6),(R u54 Z2703 54)⟩,⟨⟨(R u71 Z730 71),Z3884,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u76 Z1421 76),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3052⟩⟩,⟨⟨⟨Z35,Z3384,Z35,Z35⟩,⟨Z952,Z3986,Z952,Z952⟩,Z1573,(R u107 Z2413 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3596,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1118 7),Z4072,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,(R Z2619 u59 59)⟩,⟨⟨Z590,Z3775,Z590,Z590⟩,⟨Z1333,(R Z4149 u120 120),Z1333,Z1333⟩,(R u7 Z1968 7),(R u54 Z2760 54)⟩,⟨⟨Z789,Z3911,Z789,Z789⟩,Z1486,(R u44 (R Z2249 u12 12) 44),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z4004,Z984,Z984⟩,Z1623,(R u44 Z2442 44)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3632,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1804 44),Z2652⟩,⟨⟨(R u6 Z650 6),Z3826,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4165,Z1375,Z1375⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨Z847,Z3929,Z847,Z847⟩,Z1510,Z2331,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3506,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z4037,Z1022,Z1022⟩,(R u1 Z1653 1),(R Z2487 u108 108)⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,⟨Z1194,Z4107,Z1194,Z1194⟩,(R Z1850 u108 108),Z2675⟩,⟨⟨(R u7 Z694 7),Z3862,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1405,(R Z2063 u120 120),Z2849⟩,⟨⟨Z882,Z3948,Z882,Z882⟩,Z1530,Z2354,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,(R Z3971 u120 120),Z929,Z929⟩,Z1555,Z2380⟩,⟨⟨(R u71 Z309 71),Z3570,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z4059 u120 120),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1725,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u76 Z564 76),Z3756,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1292 u58 58),Z4137,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u54 (R u6 Z1925 6) 54),(R u54 Z2710 54)⟩,⟨⟨Z742,Z3896,Z742,Z742⟩,Z1440,(R u107 Z2214 107),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3390,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z956,Z3990,Z956,Z956⟩,Z1583,Z2418⟩,⟨⟨(R u1 Z370 1),Z3608,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1126 7),Z4076,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u107 Z1774 107),Z2630⟩,⟨⟨(R Z602 u5 5),Z3784,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1976 7),(R u54 Z2765 54)⟩,⟨⟨(R u1 Z800 1),Z3915,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2285,Z3158⟩⟩,⟨⟨⟨Z190,Z3470,Z190,Z190⟩,⟨Z992,(R Z4008 u120 120),Z992,Z992⟩,Z1633,Z2463⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨Z1168,Z4094,Z1168,Z1168⟩,Z1826,Z2656⟩,⟨⟨(R u70 Z664 70),Z3830,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1380,Z2017,Z2815⟩,⟨⟨Z858,Z3933,Z858,Z858⟩,Z1514,Z2335,Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4042,Z1035,Z1035⟩,(R u65 Z1670 65),(R u57 Z2497 57)⟩,⟨⟨(R u76 Z501 76),Z3701,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1214 u120 120),Z4111,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1860,Z2682⟩,⟨⟨(R u7 Z701 7),Z3868,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u76 Z1409 76),(R u57 Z2081 57),(R Z2856 u120 120)⟩,⟨⟨Z892,Z3952,Z892,Z892⟩,Z1534,Z2358,(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3357,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z3975,Z937,Z937⟩,Z1563,Z2385⟩,⟨⟨(R u71 Z313 71),Z3577,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4063,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,Z2595⟩,⟨⟨(R (R u76 Z576 76) u108 108),Z3762,(R (R u76 Z576 76) u108 108),(R (R u76 Z576 76) u108 108)⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,(R u70 Z1944 70),(R Z2726 u61 61)⟩,⟨⟨(R Z761 u12 12),Z3901,(R Z761 u12 12),(R Z761 u12 12)⟩,(R Z1453 u61 61),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3415,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z972,Z3994,Z972,Z972⟩,Z1592,(R u107 Z2425 107)⟩,⟨⟨(R u1 Z379 1),Z3614,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u107 Z1780 107),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z633,Z3792,Z633,Z633⟩,⟨Z1354,Z4157,Z1354,Z1354⟩,(R u71 Z1988 71),(R u54 Z2770 54)⟩,⟨⟨(R u1 Z808 1),Z3921,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1496,(R Z2300 u61 61),(R u125 Z3188 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3488,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z999,Z4012,Z999,Z999⟩,Z1637,Z2470⟩,⟨⟨(R u76 Z450 76),Z3653,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1176,(R Z4098 u120 120),Z1176,Z1176⟩,Z1832,Z2660⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,Z2033,Z2820⟩,⟨⟨Z868,Z3937,Z868,Z868⟩,Z1519,Z2340,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3521,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4046,Z1043,Z1043⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3710,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨(R u57 Z1225 57),Z4116,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),Z2689⟩,⟨⟨(R u71 Z714 71),Z3876,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u76 Z1413 76),(R u44 Z2121 44),(R u54 Z2863 54)⟩,⟨⟨Z902,Z3956,Z902,Z902⟩,Z1538,Z2362,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3376,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,Z3982,Z947,Z947⟩,Z1567,Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3589,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1105 u118 118),Z4068,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1743,Z2610⟩,⟨⟨Z580,Z3769,Z580,Z580⟩,⟨(R (R Z1320 u89 89) u122 122),Z4145,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1958,(R u54 Z2756 54)⟩,⟨⟨(R u76 Z777 76),Z3907,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1482,(R u44 Z2237 44),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z4000,Z976,Z976⟩,(R Z1612 u64 64),(R u44 Z2436 44)⟩,⟨⟨Z391,Z3618,Z391,Z391⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1795,Z2648⟩,⟨⟨(R u6 Z642 6),Z3817,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4161,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1997 71),(R u54 Z2778 54)⟩,⟨⟨(R u65 Z824 65),Z3925,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,(R u125 Z2316 125),Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3498,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4033,Z1004,Z1004⟩,(R u1 Z1644 1),(R Z2483 u108 108)⟩,⟨⟨(R u76 Z459 76),Z3663,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1186,Z4102,Z1186,Z1186⟩,(R Z1846 u108 108),Z2664⟩,⟨⟨(R u70 Z679 70),Z3858,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1399 u12 12),Z2042,Z2829⟩,⟨⟨Z875,Z3942,Z875,Z875⟩,Z1525,Z2345,Z3296⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3546,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1055 u69 69),Z4050,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1710,(R u54 Z2542 54)⟩,⟨⟨(R u107 Z516 107),Z3733,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u57 Z1232 57),Z4120,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1895,(R Z2696 u120 120)⟩,⟨⟨(R u71 Z723 71),Z3880,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u76 Z1417 76),(R u44 Z2132 44),(R u57 Z2926 57)⟩,⟨⟨Z913,Z3962,Z913,Z913⟩,Z1543,Z2369,Z3321⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
